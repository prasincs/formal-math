"""BitVec operation table for the evaluator-vs-kernel sweep (Lean 4.36), with a Python model of each definition in
Init/Data/BitVec/{Basic,BasicAux}.lean and a generator following docs/differential.md.

An input line is `op w a1 .. ak expected`. Arg kinds: 'x'/'y' a BitVec of width w (or m for the second append
operand), 'n' a Nat parameter (shift, index, width, count), 'i' an Int. Result kinds: ('bv', width_fn), 'bool', 'int',
'nat'. python3 ops.py runs the generator (JSON requests on stdin)."""
import json, random, sys

WIDTHS = [0, 1, 7, 8, 31, 32, 33, 63, 64, 65, 127, 128, 129, 256, 1000]  # 31-33 added: Lean's small-Int boundary


def toInt(x, w): return x if 2 * x < 2 ** w else x - 2 ** w
def ofInt(w, i): return i % 2 ** w                   # Python % with a positive modulus is Int.emod
def ofNat(w, n): return n % 2 ** w
def msb(x, w): return w > 0 and (x >> (w - 1)) & 1 == 1
def neg(x, w): return (2 ** w - x) % 2 ** w
def udiv(x, y): return x // y if y else 0            # Nat: x / 0 = 0
def umod(x, y): return x % y if y else x             # Nat: x % 0 = x
def shl(x, s, w): return (x << s) % 2 ** w
def nsub(a, b): return max(a - b, 0)                 # Nat truncated subtraction


def sdiv(x, y, w):
    a, b = msb(x, w), msb(y, w)
    if not a and not b: return udiv(x, y)
    if not a and b: return neg(udiv(x, neg(y, w)), w)
    if a and not b: return neg(udiv(neg(x, w), y), w)
    return udiv(neg(x, w), neg(y, w))


def srem(x, y, w):
    a, b = msb(x, w), msb(y, w)
    if not a and not b: return umod(x, y)
    if not a and b: return umod(x, neg(y, w))
    if a and not b: return neg(umod(neg(x, w), y), w)
    return neg(umod(neg(x, w), neg(y, w)), w)


def smod(x, y, w):
    a, b = msb(x, w), msb(y, w)
    if not a and not b: return umod(x, y)
    if not a and b:
        u = umod(x, neg(y, w)); return u if u == 0 else (u + y) % 2 ** w
    if a and not b:
        u = umod(neg(x, w), y); return u if u == 0 else ((2 ** w - u) + y) % 2 ** w
    return neg(umod(neg(x, w), neg(y, w)), w)


def smtUDiv(x, y, w): return 2 ** w - 1 if y == 0 else udiv(x, y)


def smtSDiv(x, y, w):
    a, b = msb(x, w), msb(y, w)
    if not a and not b: return smtUDiv(x, y, w)
    if not a and b: return neg(smtUDiv(x, neg(y, w), w), w)
    if a and not b: return neg(smtUDiv(neg(x, w), y, w), w)
    return smtUDiv(neg(x, w), neg(y, w), w)


def rotl(x, n, w):
    k = n % w if w else n                            # Nat: n % 0 = n
    return shl(x, k, w) | (x >> nsub(w, k))


def rotr(x, n, w):
    k = n % w if w else n
    return (x >> k) | shl(x, nsub(w, k), w)


def replicate(i, x, w):
    return sum(x << (w * j) for j in range(i))


def getMsbD(x, i, w): return i < w and (x >> (w - 1 - i)) & 1 == 1


BV = lambda f: ('bv', f)
same = lambda w, ns: w
# name, arg kinds, result, model(w, m, vals) ; m is the second width (append) or None
OPS = [
    ('add', 'xy', BV(same), lambda w, m, x, y: (x + y) % 2 ** w),
    ('sub', 'xy', BV(same), lambda w, m, x, y: ((2 ** w - y) + x) % 2 ** w),
    ('mul', 'xy', BV(same), lambda w, m, x, y: x * y % 2 ** w),
    ('neg', 'x', BV(same), lambda w, m, x: neg(x, w)),
    ('abs', 'x', BV(same), lambda w, m, x: neg(x, w) if msb(x, w) else x),
    ('and', 'xy', BV(same), lambda w, m, x, y: x & y),
    ('or', 'xy', BV(same), lambda w, m, x, y: x | y),
    ('xor', 'xy', BV(same), lambda w, m, x, y: x ^ y),
    ('not', 'x', BV(same), lambda w, m, x: (2 ** w - 1) ^ x),
    ('udiv', 'xy', BV(same), lambda w, m, x, y: udiv(x, y)),
    ('umod', 'xy', BV(same), lambda w, m, x, y: umod(x, y)),
    ('sdiv', 'xy', BV(same), lambda w, m, x, y: sdiv(x, y, w)),
    ('srem', 'xy', BV(same), lambda w, m, x, y: srem(x, y, w)),
    ('smod', 'xy', BV(same), lambda w, m, x, y: smod(x, y, w)),
    ('smtUDiv', 'xy', BV(same), lambda w, m, x, y: smtUDiv(x, y, w)),
    ('smtSDiv', 'xy', BV(same), lambda w, m, x, y: smtSDiv(x, y, w)),
    ('shiftLeft', 'xs', BV(same), lambda w, m, x, s: shl(x, s, w)),
    ('ushiftRight', 'xs', BV(same), lambda w, m, x, s: x >> s),
    ('sshiftRight', 'xs', BV(same), lambda w, m, x, s: ofInt(w, toInt(x, w) >> s)),
    ('rotateLeft', 'xs', BV(same), lambda w, m, x, s: rotl(x, s, w)),
    ('rotateRight', 'xs', BV(same), lambda w, m, x, s: rotr(x, s, w)),
    ('signExtend', 'vx', BV(lambda w, ns: ns[0]), lambda w, m, v, x: ofInt(v, toInt(x, w))),
    ('zeroExtend', 'vx', BV(lambda w, ns: ns[0]), lambda w, m, v, x: x if w <= v else x % 2 ** v),
    ("extractLsb'", 'slx', BV(lambda w, ns: ns[1]), lambda w, m, s, l, x: (x >> s) % 2 ** l),
    ('append', 'xy', BV(lambda w, ns: None), lambda w, m, x, y: (x << m) | y),     # y has width m
    ('replicate', 'rx', BV(lambda w, ns: None), lambda w, m, i, x: replicate(i, x, w)),
    ('toInt', 'x', 'int', lambda w, m, x: toInt(x, w)),
    ('ofInt', 'i', BV(same), lambda w, m, i: ofInt(w, i)),
    ('toNat', 'x', 'nat', lambda w, m, x: x),
    ('ofNat', 'N', BV(same), lambda w, m, n: ofNat(w, n)),
    ('msb', 'x', 'bool', lambda w, m, x: msb(x, w)),
    ('getLsbD', 'xs', 'bool', lambda w, m, x, i: (x >> i) & 1 == 1),
    ('getMsbD', 'xs', 'bool', lambda w, m, x, i: getMsbD(x, i, w)),
    ('slt', 'xy', 'bool', lambda w, m, x, y: toInt(x, w) < toInt(y, w)),
    ('sle', 'xy', 'bool', lambda w, m, x, y: toInt(x, w) <= toInt(y, w)),
    ('ult', 'xy', 'bool', lambda w, m, x, y: x < y),
    ('ule', 'xy', 'bool', lambda w, m, x, y: x <= y),
]
TABLE = {o[0]: o for o in OPS}
LEAN = {'add': 'BitVec.add', 'sub': 'BitVec.sub', 'mul': 'BitVec.mul', 'neg': 'BitVec.neg', 'abs': 'BitVec.abs',
        'and': 'BitVec.and', 'or': 'BitVec.or', 'xor': 'BitVec.xor', 'not': 'BitVec.not',
        'zeroExtend': 'BitVec.zeroExtend', "extractLsb'": "BitVec.extractLsb'"}


def parse(inp):
    """'op w [m] args... expected' -> (op, w, m, vals, expected)."""
    op, *xs = inp.split()
    w = int(xs[0]); k = 1; m = None
    if op == 'append':
        m = int(xs[1]); k = 2
    kinds = TABLE[op][1]
    vals = [int(v) for v in xs[k:k + len(kinds)]]
    exp = xs[k + len(kinds)]
    return op, w, m, vals, exp


def res_width(op, w, m, vals):
    if op == 'append': return w + m
    if op == 'replicate': return w * vals[0]
    kind = TABLE[op][2]
    return kind[1](w, vals) if isinstance(kind, tuple) else None


def model(op, w, m, vals):
    return TABLE[op][3](w, m, *vals)


def show(op, v):
    return str(v).lower() if isinstance(v, bool) else str(v)


def truth(inp):
    op, w, m, vals, exp = parse(inp)
    r, kind = model(op, w, m, vals), TABLE[op][2]
    if isinstance(kind, tuple):
        return r == int(exp) % 2 ** res_width(op, w, m, vals)
    return show(op, r) == exp


def bvlit(v, w):
    return f'({v}#{w})'


def prop(inp):
    op, w, m, vals, exp = parse(inp)
    kinds, kind = TABLE[op][1], TABLE[op][2]
    fn = LEAN.get(op, f'BitVec.{op}')
    args = []
    for k, v in zip(kinds, vals):
        if k == 'x': args.append(bvlit(v, w))
        elif k == 'y': args.append(bvlit(v, m if op == 'append' else w))
        elif k == 'i': args.append(f'({v} : Int)')
        else: args.append(str(v))
    if op == 'ofInt': args = [str(w)] + args
    if op == 'ofNat': args = [str(w)] + args
    call = f'{fn} ' + ' '.join(args)
    if isinstance(kind, tuple):
        rw = {'append': f'({w}+{m})', 'replicate': f'({w}*{vals[0]})'}.get(op, str(res_width(op, w, m, vals)))
        return f'{call} = ({exp}#{rw})'
    if kind == 'int': return f'{call} = ({exp} : Int)'
    if kind == 'nat': return f'{call} = {exp}'
    return f'{call} = {exp}'


# ---- generator -------------------------------------------------------------------------------------------------------
def gen():
    for line in sys.stdin:
        r = json.loads(line)
        rnd, drawn = random.Random(r['seed']), []

        def draw(n):
            k = len(drawn)
            v = min(r['choices'][k], n - 1) if k < len(r['choices']) else (
                rnd.randrange(n) if r['seed'] is not None else 0)
            drawn.append(v)
            return v

        def width():
            return WIDTHS[draw(len(WIDTHS))]

        def value(w):
            """Edge values first: 0, 1, all ones, intMin, intMax, 2^k, 2^k - 1, 2^k + 1, then random."""
            if w == 0: return 0
            M = 2 ** w
            c = draw(9)
            if c == 0: return 0
            if c == 1: return 1 % M
            if c == 2: return M - 1
            if c == 3: return 2 ** (w - 1)
            if c == 4: return 2 ** (w - 1) - 1
            if c in (5, 6, 7):
                k = draw(w)
                return (2 ** k + (0, -1, 1)[c - 5]) % M
            return sum(draw(2 ** 31) << (31 * j) for j in range((w + 30) // 31)) % M

        def amount(w):
            """Shift / index amounts at, below and above the width."""
            c = draw(9)
            return [0, 1, max(w - 1, 0), w, w + 1, 2 * w, w + 64, draw(3 * w + 3), draw(4097)][c]

        def integer(w):
            c = draw(6)
            v = value(w) if w else 0
            M = 2 ** w
            return [v, -v, v - M, v + M, -v - M, v * (M + 1) - 3][c]

        op = OPS[draw(len(OPS))]
        name, kinds = op[0], op[1]
        w = width()
        m = width() if name == 'append' else None
        vals = []
        for k in kinds:
            if k == 'x': vals.append(value(w))
            elif k == 'y': vals.append(value(m if name == 'append' else w))
            elif k == 's': vals.append(amount(w))
            elif k == 'v': vals.append(width())
            elif k == 'l': vals.append(width())
            elif k == 'r': vals.append(draw(4) if w <= 256 else draw(3))
            elif k == 'i': vals.append(integer(w))
            elif k == 'N': vals.append(integer(w + draw(3) * 64))
        if name == 'ofNat': vals = [abs(vals[0])]
        out = model(name, w, m, vals)
        rw = res_width(name, w, m, vals)
        if draw(8) == 7:                                                  # about 1 in 8 made false
            d = draw(3) + 1
            if isinstance(out, bool): out = not out
            elif rw is not None: out = (out + d) % 2 ** rw
            else: out = out + d
        inp = ' '.join([name, str(w)] + ([str(m)] if m is not None else []) + [str(v) for v in vals] + [show(name, out)])
        print(json.dumps({'id': r['id'], 'prop': prop(inp), 'input': inp, 'choices': drawn}), flush=True)


if __name__ == '__main__':
    gen()
