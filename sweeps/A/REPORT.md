# Sweep A report: strings, characters, bytes and arrays (Lean 4.36.0)

From session_01CdGEY7jfMAzSB9PyrB6Lrr. Nothing pushed, no PRs, nothing filed upstream. All files are in the scratchpad: /tmp/claude-0/s/343475315848/scratchpad/strsweep.

**Result: 0 disagreements.** That covers 95,075 kernel-judged cases over 106 ops, 14,783 fast-engine-only cases over 5 more ops, and 78,754 distinct theorems, all accepted by all six kernels. The planted bug was caught and shrunk.

Setup notes:
- Lean 4.36.0 was installed from the GitHub tarball (`lean --version`: 4.36.0, commit 611c117b).
- `tools/tests/test_lean_diff.py` first failed (12 failures): the fixtures pin v4.33.1, and elan's host release.lean-lang.org is refused by the proxy. I installed the 4.33.1 tarball from GitHub and linked it with elan; then 15/15 tests passed.
- Also installed: zstd and bubblewrap (apt).

## 1. Target and scope

The table is `sops.py OPS`. Each op was first checked with `decide +kernel`. Values are small, with edges:
- characters of 1 to 4 UTF-8 bytes at every size boundary: U+0, 7F, 80, 7FF, 800, D7FF, E000, FFFF, 10000, 10FFFF; plus `"`, `\`, newline and NUL;
- positions at character starts, inside multi-byte characters, at the end, and up to 3 past the end;
- reversed and out-of-range bounds;
- indices up to size+8;
- byte arrays of 0 to 15 bytes, sizes near 8 for the u64 reads, and UTF-8 fragments (overlong, surrogate, >10FFFF, truncated, FF/FE) for `fromUTF8`;
- equal, prefix and extension string pairs, so that `=`, `<`, `isPrefixOf` and the `startsWith`/`endsWith` ops are often true.

**Kernel-judged (106 ops):**
- **String:**
  - length, utf8ByteSize, push, pushn, append, ofList, toList;
  - decEq, `<`, `≤`, compare;
  - isPrefixOf, startsWith, endsWith, intercalate, capitalize, front;
  - take, drop, takeEnd, dropEnd (Slice→toString);
  - toUTF8, fromUTF8?, fromUTF8!;
  - Pos.Raw: isValid, get, get?, get!, get' and next' (via `if h : atEnd`), next, prev, atEnd, extract, set;
  - getUTF8Byte, decodeChar (with proofs);
  - String.extract and String.Pos.set on valid `s.Pos` (via `pos?`; this is the `lean_string_utf8_extract_fast` path);
  - Legacy.Iterator: forward, then curr, remainingToString and prev.
- **Char:** ofNat (surrogates, ≥0x110000, 2^32+97, 2^64), utf8Size, toUpper, toLower, isWhitespace, isAlphanum.
- **Substring.Raw**, built directly as ⟨s, ⟨b⟩, ⟨e⟩⟩ with invalid, reversed or past-end bounds: toString, drop, take, extract, front, get, next, prev, isEmpty, bsize, `==`.
- **ByteArray:**
  - size, push, get!, get (proof), set!, set (proof);
  - copySlice (exact true and false), extract, append, compare, `<`;
  - toUInt64LE! and toUInt64BE! (any size);
  - readLE and readBE at an offset (`extract o (o+8)`), writeLE at an offset (copySlice of 8 bytes), near and past the end;
  - foldl and forIn (implemented_by).
- **Array Nat:**
  - size, push, pop, `[i]!`, `[i]?`, getD, `[i]` (proof);
  - set!, set, swap (proofs), swapIfInBounds, modify, replicate, extract;
  - foldl, foldr, map, mapIdx, any, all, mapM (Option), foldlM (Option), forIn with break, attach;
  - reverse, append, eraseIdxIfInBounds, insertIdxIfInBounds.

**Fast-engine-only (compiled, compiled with literals, interpreter, model; no kernel):**
- String.splitOn (small alphabet a/b/é/€, so empty and overlapping separators come up often), toNat?, toInt?, isNat, isInt;
- inputs mix signs, `+`, leading zeros, `_` in every position, U+0661, U+FF10, spaces and letters.
- These are kept apart because the kernel gets stuck on all of them. `decide +kernel` reports "failed to reduce":
  - `splitOn` → `splitOnAux` is well-founded recursion;
  - `toNat?`/`toInt?`/`String.foldl` go through Slice iteration, where the kernel stops at a `match` (probably `extrinsicFix`, which is `if h : WellFounded R` under `Classical`).

**Excluded, and why:**
- String.hash, ByteArray.hash: `opaque` (the kernel has no body), and both fast engines call the same C function.
- String.foldl: the kernel is stuck, as above.
- `String.Internal.*` and `Substring.Raw.Internal.*` (posOf, offsetOfPos, trim, nextWhile, …): `opaque` externs with no kernel body. Their public counterparts are Lean defs and are tested above.
- uget, uset, usize, ugetUTF8Byte, Array.uget/uset/usize: USize is out of scope.
- `memcmpStr`: not reachable under that name in 4.36.
- `mapMonoM`: not covered.
- Array.getInternal, get!Internal, fset, fswap, pop, mk_array: reached through `[i]`, `[i]!`, set, swap, pop and replicate.

## 2. Runs

Commands (in /tmp/claude-0/s/343475315848/scratchpad/strsweep):
- `seq 100 149 | xargs -P 4 -I{} ./sweep.sh {}`. For each seed:
  - `lean_diff.py rt --generate "python3 sops.py gen" --examples 2000 --seed S --kernel-sample 100000 --header Header.lean -- python3 impl.py rt/.lake/build/bin/engine`;
  - the same with `--kernel-sample 0 -- python3 impl_lit.py lits/S`.
- `seq 300 309 | xargs -P 4 -I{} ./sweepx.sh {}` (`SOPS_TABLE=x`).
- `python3 kernels.py kall 100:2000 … 149:2000 && cd kall && lake build && lake check --paranoid`.

Times are summed seconds per engine, on 4 cores.

| Engines | Cases | False | Disagreements | Time |
|---|---|---|---|---|
| compiled at run time + model vs interpreter, **kernel on every case** (50 runs) | 95,075 | 12,421 | 0 | impl 4 s, eval 1,155 s, kernel 1,447 s; sweep wall time 1,401 s |
| compiled with literals vs interpreter (same 50 seeds) | 95,075 | 12,421 | 0 | impl (lake build + run) 1,780 s, eval 1,084 s |
| model vs compiled (`model.*.log`) | 109,858 | n/a | 0 | n/a |
| fast-only table: compiled at run time + model vs interpreter (10 runs) | 14,783 | 2,139 | 0 | 96 s wall time for both rows |
| fast-only table: compiled with literals vs interpreter | 14,783 | 2,139 | 0 | (same 96 s) |
| six kernels, `lake check --paranoid`: 78,754 distinct theorems in 40 modules of ≤2,000 | 78,754 | n/a | 0 rejections | build 415 s, check 2,552 s |

Six kernels all accept: Lean default, Lean paranoid, lean4lean, nanoda, con-leche, con-ron. The kernels' theorems are `decide P = b` with b the model's answer, so each one also checks the model.

I edited `sops.py` during the main sweep (adding the fast-only table). To confirm the edits did not change the generated cases, I regenerated seeds 100 and 149: the case names and ops match the engines' logs in order (1,924 and 1,901 cases).

## 3. FINDINGS.md

# Evaluator-vs-kernel sweep (strings, chars, bytes, arrays): findings

| Run | Cases | False | Disagreements | Kernel-judged | Kernel rejections |
|---|---|---|---|---|---|
| lit.100 | 1924 | 246 | 0 | 0 | 0 |
| lit.101 | 1898 | 267 | 0 | 0 | 0 |
| lit.102 | 1917 | 234 | 0 | 0 | 0 |
| lit.103 | 1927 | 262 | 0 | 0 | 0 |
| lit.104 | 1905 | 236 | 0 | 0 | 0 |
| lit.105 | 1881 | 265 | 0 | 0 | 0 |
| lit.106 | 1911 | 249 | 0 | 0 | 0 |
| lit.107 | 1907 | 242 | 0 | 0 | 0 |
| lit.108 | 1877 | 229 | 0 | 0 | 0 |
| lit.109 | 1900 | 279 | 0 | 0 | 0 |
| lit.110 | 1918 | 254 | 0 | 0 | 0 |
| lit.111 | 1895 | 266 | 0 | 0 | 0 |
| lit.112 | 1895 | 234 | 0 | 0 | 0 |
| lit.113 | 1910 | 241 | 0 | 0 | 0 |
| lit.114 | 1901 | 195 | 0 | 0 | 0 |
| lit.115 | 1892 | 225 | 0 | 0 | 0 |
| lit.116 | 1908 | 254 | 0 | 0 | 0 |
| lit.117 | 1906 | 252 | 0 | 0 | 0 |
| lit.118 | 1899 | 256 | 0 | 0 | 0 |
| lit.119 | 1917 | 249 | 0 | 0 | 0 |
| lit.120 | 1893 | 239 | 0 | 0 | 0 |
| lit.121 | 1887 | 240 | 0 | 0 | 0 |
| lit.122 | 1902 | 261 | 0 | 0 | 0 |
| lit.123 | 1901 | 268 | 0 | 0 | 0 |
| lit.124 | 1886 | 261 | 0 | 0 | 0 |
| lit.125 | 1902 | 237 | 0 | 0 | 0 |
| lit.126 | 1910 | 235 | 0 | 0 | 0 |
| lit.127 | 1890 | 244 | 0 | 0 | 0 |
| lit.128 | 1920 | 233 | 0 | 0 | 0 |
| lit.129 | 1901 | 275 | 0 | 0 | 0 |
| lit.130 | 1896 | 249 | 0 | 0 | 0 |
| lit.131 | 1895 | 256 | 0 | 0 | 0 |
| lit.132 | 1914 | 251 | 0 | 0 | 0 |
| lit.133 | 1931 | 254 | 0 | 0 | 0 |
| lit.134 | 1907 | 234 | 0 | 0 | 0 |
| lit.135 | 1889 | 233 | 0 | 0 | 0 |
| lit.136 | 1913 | 265 | 0 | 0 | 0 |
| lit.137 | 1898 | 269 | 0 | 0 | 0 |
| lit.138 | 1891 | 221 | 0 | 0 | 0 |
| lit.139 | 1912 | 236 | 0 | 0 | 0 |
| lit.140 | 1901 | 247 | 0 | 0 | 0 |
| lit.141 | 1888 | 236 | 0 | 0 | 0 |
| lit.142 | 1879 | 246 | 0 | 0 | 0 |
| lit.143 | 1897 | 231 | 0 | 0 | 0 |
| lit.144 | 1893 | 265 | 0 | 0 | 0 |
| lit.145 | 1899 | 255 | 0 | 0 | 0 |
| lit.146 | 1913 | 278 | 0 | 0 | 0 |
| lit.147 | 1903 | 243 | 0 | 0 | 0 |
| lit.148 | 1875 | 268 | 0 | 0 | 0 |
| lit.149 | 1901 | 256 | 0 | 0 | 0 |
| rt.100 | 1924 | 246 | 0 | 1924 | 0 |
| rt.101 | 1898 | 267 | 0 | 1898 | 0 |
| rt.102 | 1917 | 234 | 0 | 1917 | 0 |
| rt.103 | 1927 | 262 | 0 | 1927 | 0 |
| rt.104 | 1905 | 236 | 0 | 1905 | 0 |
| rt.105 | 1881 | 265 | 0 | 1881 | 0 |
| rt.106 | 1911 | 249 | 0 | 1911 | 0 |
| rt.107 | 1907 | 242 | 0 | 1907 | 0 |
| rt.108 | 1877 | 229 | 0 | 1877 | 0 |
| rt.109 | 1900 | 279 | 0 | 1900 | 0 |
| rt.110 | 1918 | 254 | 0 | 1918 | 0 |
| rt.111 | 1895 | 266 | 0 | 1895 | 0 |
| rt.112 | 1895 | 234 | 0 | 1895 | 0 |
| rt.113 | 1910 | 241 | 0 | 1910 | 0 |
| rt.114 | 1901 | 195 | 0 | 1901 | 0 |
| rt.115 | 1892 | 225 | 0 | 1892 | 0 |
| rt.116 | 1908 | 254 | 0 | 1908 | 0 |
| rt.117 | 1906 | 252 | 0 | 1906 | 0 |
| rt.118 | 1899 | 256 | 0 | 1899 | 0 |
| rt.119 | 1917 | 249 | 0 | 1917 | 0 |
| rt.120 | 1893 | 239 | 0 | 1893 | 0 |
| rt.121 | 1887 | 240 | 0 | 1887 | 0 |
| rt.122 | 1902 | 261 | 0 | 1902 | 0 |
| rt.123 | 1901 | 268 | 0 | 1901 | 0 |
| rt.124 | 1886 | 261 | 0 | 1886 | 0 |
| rt.125 | 1902 | 237 | 0 | 1902 | 0 |
| rt.126 | 1910 | 235 | 0 | 1910 | 0 |
| rt.127 | 1890 | 244 | 0 | 1890 | 0 |
| rt.128 | 1920 | 233 | 0 | 1920 | 0 |
| rt.129 | 1901 | 275 | 0 | 1901 | 0 |
| rt.130 | 1896 | 249 | 0 | 1896 | 0 |
| rt.131 | 1895 | 256 | 0 | 1895 | 0 |
| rt.132 | 1914 | 251 | 0 | 1914 | 0 |
| rt.133 | 1931 | 254 | 0 | 1931 | 0 |
| rt.134 | 1907 | 234 | 0 | 1907 | 0 |
| rt.135 | 1889 | 233 | 0 | 1889 | 0 |
| rt.136 | 1913 | 265 | 0 | 1913 | 0 |
| rt.137 | 1898 | 269 | 0 | 1898 | 0 |
| rt.138 | 1891 | 221 | 0 | 1891 | 0 |
| rt.139 | 1912 | 236 | 0 | 1912 | 0 |
| rt.140 | 1901 | 247 | 0 | 1901 | 0 |
| rt.141 | 1888 | 236 | 0 | 1888 | 0 |
| rt.142 | 1879 | 246 | 0 | 1879 | 0 |
| rt.143 | 1897 | 231 | 0 | 1897 | 0 |
| rt.144 | 1893 | 265 | 0 | 1893 | 0 |
| rt.145 | 1899 | 255 | 0 | 1899 | 0 |
| rt.146 | 1913 | 278 | 0 | 1913 | 0 |
| rt.147 | 1903 | 243 | 0 | 1903 | 0 |
| rt.148 | 1875 | 268 | 0 | 1875 | 0 |
| rt.149 | 1901 | 256 | 0 | 1901 | 0 |
| x.lit.300 | 1472 | 200 | 0 | 0 | 0 |
| x.lit.301 | 1479 | 247 | 0 | 0 | 0 |
| x.lit.302 | 1484 | 202 | 0 | 0 | 0 |
| x.lit.303 | 1496 | 207 | 0 | 0 | 0 |
| x.lit.304 | 1465 | 206 | 0 | 0 | 0 |
| x.lit.305 | 1501 | 225 | 0 | 0 | 0 |
| x.lit.306 | 1449 | 215 | 0 | 0 | 0 |
| x.lit.307 | 1510 | 225 | 0 | 0 | 0 |
| x.lit.308 | 1459 | 199 | 0 | 0 | 0 |
| x.lit.309 | 1468 | 213 | 0 | 0 | 0 |
| x.rt.300 | 1472 | 200 | 0 | 0 | 0 |
| x.rt.301 | 1479 | 247 | 0 | 0 | 0 |
| x.rt.302 | 1484 | 202 | 0 | 0 | 0 |
| x.rt.303 | 1496 | 207 | 0 | 0 | 0 |
| x.rt.304 | 1465 | 206 | 0 | 0 | 0 |
| x.rt.305 | 1501 | 225 | 0 | 0 | 0 |
| x.rt.306 | 1449 | 215 | 0 | 0 | 0 |
| x.rt.307 | 1510 | 225 | 0 | 0 | 0 |
| x.rt.308 | 1459 | 199 | 0 | 0 | 0 |
| x.rt.309 | 1468 | 213 | 0 | 0 | 0 |
| model logs | 109858 | - | - | - | - |
| kernels.log | - | - | - | - | 6 kernels accept: Lean paranoid, lean4lean, nanoda, con-leche, con-ron, Lean default |
| **total (rt + lit + x runs)** | 219716 | 29120 | 0 | 95075 | 0 |

## Findings (0)

None.


## 4. Real findings

None. Two candidates were checked by hand and found to agree everywhere:
- `next'` and `get'` at positions inside a multi-byte character. The docstring of `next'` calls this "unspecified", but its Lean body gives `p+1`, and the C cold paths in lean.h match.
- `toUInt64LE!`/`BE!` on sizes other than 8: `assert!` panics and returns 0 in every engine.

My model had one bug, fixed before the sweep: it zero-padded those reads instead of returning 0.

Other behaviour confirmed in all engines (not bugs; listed because they surprise):
- `"+5".toInt? = none`, and `"aaa".splitOn "aa" = ["", "a"]`;
- `ByteArray.copySlice` ignores `exact`;
- `copySlice` with destOff past the end appends;
- `Pos.Raw.get` at an invalid position returns `'A'`.

## 5. Planted-bug control

A runtime engine whose `Pos.Raw.prev` returns `p-1` when `p` is not a valid position (`rtbug/`), run on seed 2 with 2,000 examples:
- 2 disagreements; the kernel sides with the evaluator in both;
- they shrink to `(String.Pos.Raw.prev "\u0800aa" ⟨2⟩).byteIdx = 1` (3 steps) and `(String.Pos.Raw.prev "a\u0800" ⟨3⟩).byteIdx = 2` (4 steps). Both are false props (the correct values are 0 and 1), and the bug engine answered true.

Report: `aux/control.json`.

## 6. Harness files

===== FILE strsweep/sops.py =====
"""Strings, characters, bytes and arrays in Lean 4.36: one table drives the generator, the Python model, the Lean
propositions and the compiled executable (same protocol as the scalar ops.py).

  sops.py gen            lean_diff generator (JSON lines in/out)
  sops.py main > M.lean  compiled engine: reads "name<TAB>op tok... expected", prints "name true|false"

Every op is (name, argument types, result type, model, Lean template). The template's {0}, {1}... are the arguments;
they become literals in propositions and parsed variables in the compiled engine. Inputs cross the process boundary as
one token per value: strings as code points, bytes as hex (see ENC / PARSE).
"""
import json, random, sys

# ---------------------------------------------------------------- model helpers (Lean 4.36 semantics)
DEFAULT_CHAR = 'A'
def usz(c): return len(c.encode())
def u8(s): return s.encode()
def starts(s):
    """byte offset -> char starting there"""
    out, i = {}, 0
    for c in s:
        out[i] = c
        i += usz(c)
    return out
def get_opt(s, p): return starts(s).get(p)
def get(s, p): return starts(s).get(p, DEFAULT_CHAR)
def nxt(s, p): return p + usz(get(s, p))
def prev(s, p):                                  # Pos.Raw.utf8PrevAux
    i = 0
    for c in s:
        i2 = i + usz(c)
        if p <= i2: return i
        i = i2
    return max(p - 1, 0)
def at_end(s, p): return p >= len(u8(s))
def is_valid(s, p):
    b = u8(s)
    return (b[p] & 0xC0) != 0x80 if p < len(b) else p == len(b)
def extract(s, b, e):                            # Pos.Raw.extract (go₁ / go₂)
    if b >= e: return ''
    st = starts(s)
    if b not in st: return ''
    out, i = [], b
    for c in s[len(u8(s)[:b].decode()):]:
        if i == e: break
        out.append(c)
        i += usz(c)
    return ''.join(out)
def setc(s, p, c):
    st = starts(s)
    if p not in st: return s
    k = len(u8(s)[:p].decode())
    return s[:k] + c + s[k + 1:]
def up(c): return chr(ord(c) - 32) if 'a' <= c <= 'z' else c
def low(c): return chr(ord(c) + 32) if 'A' <= c <= 'Z' else c
def char_of_nat(n): return chr(n) if n < 0xD800 or 0xDFFF < n < 0x110000 else '\0'
def cmp(a, b): return (a > b) - (a < b)
def from_utf8(b):
    try: return b.decode('utf-8', 'strict')
    except UnicodeDecodeError: return None
def ss_bsize(ss): return max(ss[2] - ss[1], 0)
def ss_next(ss, p):
    s, b, e = ss
    return p if b + p == e else nxt(s, b + p) - b
def ss_prev(ss, p):
    s, b, e = ss
    return p if b + p == b else max(prev(s, b + p) - b, 0)
def ss_nextn(ss, n, p):
    for _ in range(n): p = ss_next(ss, p)
    return p
def ss_tostr(ss): return extract(ss[0], ss[1], ss[2])
def ss_drop(ss, n): return (ss[0], ss_nextn(ss, n, 0) + ss[1], ss[2])
def ss_take(ss, n): return (ss[0], ss[1], ss_nextn(ss, n, 0) + ss[1])
def ss_extract(ss, b2, e2):
    s, b, e = ss
    return ('', 0, 0) if b2 >= e2 else (s, min(e, b2 + b), min(e, e2 + b))
def ss_repair(ss):
    s, b, e = ss
    n = len(u8(s))
    return (s, b if is_valid(s, b) else n, e if is_valid(s, e) else n)
def substr_eq(s1, p1, s2, p2, sz):
    if not (p1 + sz <= len(u8(s1)) and p2 + sz <= len(u8(s2))): return False
    o1, o2, stop = p1, p2, p1 + sz
    while o1 < stop:
        c1, c2 = get(s1, o1), get(s2, o2)
        if c1 != c2: return False
        o1, o2 = o1 + usz(c1), o2 + usz(c2)
    return True
def ss_beq(a, b):
    a, b = ss_repair(a), ss_repair(b)
    return ss_bsize(a) == ss_bsize(b) and substr_eq(a[0], a[1], b[0], b[1], ss_bsize(a))
def copy_slice(src, so, dest, do, ln):
    k = min(ln, max(len(src) - so, 0))
    return dest[:do] + src[so:so + ln] + dest[do + k:]
def le64(b): return int.from_bytes(b, 'little') if len(b) == 8 else 0   # assert! failed: panic, default 0
def be64(b): return int.from_bytes(b, 'big') if len(b) == 8 else 0
def it_forward(s, n):
    p = 0
    for _ in range(n): p = nxt(s, p)                # Legacy.Iterator.next does not stop at the end
    return p
def arr_loop(a):
    acc = 0
    for x in a:
        if x == 9: break
        acc = acc * 3 + x
    return acc
def opt_map(a):
    return None if 7 in a else [x + 1 for x in a]
def opt_fold(a):
    acc = 0
    for x in a:
        if x == 7: return None
        acc = acc * 3 + x
    return acc

# ---------------------------------------------------------------- the table
OPS = []
def op(name, args, res, f, tmpl): OPS.append((name, args, res, f, tmpl))

DITE_GET1 = 'if h : String.Pos.Raw.atEnd {0} {1} then \'Z\' else String.Pos.Raw.get\' {0} {1} h'
op('String.length', ['Str'], 'Nat', len, 'String.length {0}')
op('String.utf8ByteSize', ['Str'], 'Nat', lambda s: len(u8(s)), 'String.utf8ByteSize {0}')
op('String.push', ['Str', 'Chr'], 'Str', lambda s, c: s + c, 'String.push {0} {1}')
op('String.pushn', ['Str', 'Chr', 'Cnt'], 'Str', lambda s, c, n: s + c * n, 'String.pushn {0} {1} {2}')
op('String.append', ['Str', 'Str'], 'Str', lambda a, b: a + b, 'String.append {0} {1}')
op('String.ofList', ['ChrList'], 'Str', lambda l: ''.join(l), 'String.ofList {0}')
op('String.toList', ['Str'], 'ChrList', list, 'String.toList {0}')
op('String.decEq', ['Str', 'Str'], 'Bool', lambda a, b: a == b, 'decide ({0} = {1})')
op('String.lt', ['Str', 'Str'], 'Bool', lambda a, b: a < b, 'decide ({0} < {1})')
op('String.le', ['Str', 'Str'], 'Bool', lambda a, b: a <= b, 'decide ({0} ≤ {1})')
op('String.compare', ['Str', 'Str'], 'Ord', cmp, 'compare {0} {1}')
op('String.isPrefixOf', ['Str', 'Str'], 'Bool', lambda a, b: b.startswith(a), 'String.isPrefixOf {0} {1}')
op('String.startsWith', ['Str', 'Str'], 'Bool', lambda a, b: a.startswith(b), 'String.startsWith {0} {1}')
op('String.endsWith', ['Str', 'Str'], 'Bool', lambda a, b: a.endswith(b), 'String.endsWith {0} {1}')
op('String.intercalate', ['Str', 'StrList'], 'Str', lambda s, l: s.join(l), 'String.intercalate {0} {1}')
op('String.capitalize', ['Str'], 'Str', lambda s: setc(s, 0, up(get(s, 0))), 'String.capitalize {0}')
op('String.front', ['Str'], 'Chr', lambda s: s[0] if s else DEFAULT_CHAR, 'String.front {0}')
op('String.take', ['Str', 'Cnt'], 'Str', lambda s, n: s[:n], '(String.take {0} {1}).toString')
op('String.drop', ['Str', 'Cnt'], 'Str', lambda s, n: s[n:], '(String.drop {0} {1}).toString')
op('String.takeEnd', ['Str', 'Cnt'], 'Str', lambda s, n: s[max(len(s) - n, 0):], '(String.takeEnd {0} {1}).toString')
op('String.dropEnd', ['Str', 'Cnt'], 'Str', lambda s, n: s[:max(len(s) - n, 0)], '(String.dropEnd {0} {1}).toString')
op('String.toUTF8', ['Str'], 'U8Arr', lambda s: list(u8(s)), '(String.toUTF8 {0}).data')
op('String.fromUTF8?', ['Utf8'], 'OptStr', from_utf8, 'String.fromUTF8? {0}')
op('String.fromUTF8!', ['Utf8'], 'Str', lambda b: from_utf8(b) or '', 'String.fromUTF8! {0}')
op('Pos.Raw.isValid', ['Str', 'Pos'], 'Bool', is_valid, 'String.Pos.Raw.isValid {0} {1}')
op('Pos.Raw.get', ['Str', 'Pos'], 'Chr', get, 'String.Pos.Raw.get {0} {1}')
op('Pos.Raw.get?', ['Str', 'Pos'], 'OptChr', get_opt, 'String.Pos.Raw.get? {0} {1}')
op('Pos.Raw.get!', ['Str', 'Pos'], 'Chr', get, 'String.Pos.Raw.get! {0} {1}')
op("Pos.Raw.get'", ['Str', 'Pos'], 'Chr', lambda s, p: 'Z' if at_end(s, p) else get(s, p), DITE_GET1)
op('Pos.Raw.next', ['Str', 'Pos'], 'Nat', nxt, '(String.Pos.Raw.next {0} {1}).byteIdx')
op("Pos.Raw.next'", ['Str', 'Pos'], 'Nat', lambda s, p: 999 if at_end(s, p) else nxt(s, p),
   "if h : String.Pos.Raw.atEnd {0} {1} then 999 else (String.Pos.Raw.next' {0} {1} h).byteIdx")
op('Pos.Raw.prev', ['Str', 'Pos'], 'Nat', prev, '(String.Pos.Raw.prev {0} {1}).byteIdx')
op('Pos.Raw.atEnd', ['Str', 'Pos'], 'Bool', at_end, 'String.Pos.Raw.atEnd {0} {1}')
op('Pos.Raw.extract', ['Str', 'Pos', 'Pos'], 'Str', extract, 'String.Pos.Raw.extract {0} {1} {2}')
op('Pos.Raw.set', ['Str', 'Pos', 'Chr'], 'Str', setc, 'String.Pos.Raw.set {0} {1} {2}')
op('String.getUTF8Byte', ['Str', 'Pos'], 'U8', lambda s, p: u8(s)[p] if p < len(u8(s)) else 0,
   'if h : {1} < String.rawEndPos {0} then String.getUTF8Byte {0} {1} h else 0')
op('String.decodeChar', ['Str', 'Nat'], 'Chr', lambda s, i: get_opt(s, i) or 'Z',
   "if h : ((String.toByteArray {0}).utf8DecodeChar? {1}).isSome then String.decodeChar {0} {1} h else 'Z'")
op('String.extract', ['Str', 'Pos', 'Pos'], 'Str',
   lambda s, b, e: (u8(s)[b:e].decode() if b < e else '') if is_valid(s, b) and is_valid(s, e) else '∅',
   "match String.pos? {0} {1}, String.pos? {0} {2} with | some b, some e => String.extract b e | _, _ => \"∅\"")
op('String.Pos.set', ['Str', 'Pos', 'Chr'], 'Str',
   lambda s, p, c: setc(s, p, c) if is_valid(s, p) and not at_end(s, p) else '∅',
   "match String.pos? {0} {1} with | some p => (if h : p ≠ String.endPos {0} then String.Pos.set p {2} h else \"∅\") | none => \"∅\"")
op('Legacy.Iterator.curr', ['Str', 'Cnt'], 'Chr', lambda s, n: get(s, it_forward(s, n)),
   '(String.Legacy.Iterator.forward (String.Legacy.iter {0}) {1}).curr')
op('Legacy.Iterator.remaining', ['Str', 'Cnt'], 'Str', lambda s, n: extract(s, it_forward(s, n), len(u8(s))),
   '(String.Legacy.Iterator.forward (String.Legacy.iter {0}) {1}).remainingToString')
op('Legacy.Iterator.prevPos', ['Str', 'Cnt'], 'Nat', lambda s, n: prev(s, it_forward(s, n)),
   '(String.Legacy.Iterator.forward (String.Legacy.iter {0}) {1}).prev.i.byteIdx')

op('Char.ofNat', ['CNat'], 'Chr', char_of_nat, 'Char.ofNat {0}')
op('Char.utf8Size', ['Chr'], 'Nat', usz, 'Char.utf8Size {0}')
op('Char.toUpper', ['Chr'], 'Chr', up, 'Char.toUpper {0}')
op('Char.toLower', ['Chr'], 'Chr', low, 'Char.toLower {0}')
op('Char.isWhitespace', ['Chr'], 'Bool', lambda c: c in ' \t\r\n', 'Char.isWhitespace {0}')
op('Char.isAlphanum', ['Chr'], 'Bool', lambda c: c.isascii() and c.isalnum(), 'Char.isAlphanum {0}')

op('Substring.toString', ['SS'], 'Str', ss_tostr, 'Substring.Raw.toString {0}')
op('Substring.drop', ['SS', 'Cnt'], 'Str', lambda ss, n: ss_tostr(ss_drop(ss, n)), '(Substring.Raw.drop {0} {1}).toString')
op('Substring.take', ['SS', 'Cnt'], 'Str', lambda ss, n: ss_tostr(ss_take(ss, n)), '(Substring.Raw.take {0} {1}).toString')
op('Substring.extract', ['SS', 'Pos', 'Pos'], 'Str', lambda ss, b, e: ss_tostr(ss_extract(ss, b, e)),
   '(Substring.Raw.extract {0} {1} {2}).toString')
op('Substring.front', ['SS'], 'Chr', lambda ss: get(ss[0], ss[1]), 'Substring.Raw.front {0}')
op('Substring.get', ['SS', 'Pos'], 'Chr', lambda ss, p: get(ss[0], ss[1] + p), 'Substring.Raw.get {0} {1}')
op('Substring.next', ['SS', 'Pos'], 'Nat', ss_next, '(Substring.Raw.next {0} {1}).byteIdx')
op('Substring.prev', ['SS', 'Pos'], 'Nat', ss_prev, '(Substring.Raw.prev {0} {1}).byteIdx')
op('Substring.isEmpty', ['SS'], 'Bool', lambda ss: ss_bsize(ss) == 0, 'Substring.Raw.isEmpty {0}')
op('Substring.bsize', ['SS'], 'Nat', ss_bsize, 'Substring.Raw.bsize {0}')
op('Substring.beq', ['SS', 'SS'], 'Bool', ss_beq, '{0} == {1}')

op('ByteArray.size', ['Bytes'], 'Nat', len, 'ByteArray.size {0}')
op('ByteArray.push', ['Bytes', 'U8'], 'U8Arr', lambda b, v: list(b) + [v], '(ByteArray.push {0} {1}).data')
op('ByteArray.get!', ['Bytes', 'Idx'], 'U8', lambda b, i: b[i] if i < len(b) else 0, 'ByteArray.get! {0} {1}')
op('ByteArray.get', ['Bytes', 'Idx'], 'U8', lambda b, i: b[i] if i < len(b) else 0,
   'if h : {1} < ByteArray.size {0} then ByteArray.get {0} {1} h else 0')
op('ByteArray.set!', ['Bytes', 'Idx', 'U8'], 'U8Arr',
   lambda b, i, v: list(b[:i]) + [v] + list(b[i + 1:]) if i < len(b) else list(b), '(ByteArray.set! {0} {1} {2}).data')
op('ByteArray.set', ['Bytes', 'Idx', 'U8'], 'U8Arr',
   lambda b, i, v: list(b[:i]) + [v] + list(b[i + 1:]) if i < len(b) else list(b),
   '(if h : {1} < ByteArray.size {0} then ByteArray.set {0} {1} {2} h else {0}).data')
op('ByteArray.copySlice', ['Bytes', 'Idx', 'Bytes', 'Idx', 'Idx'], 'U8Arr',
   lambda s, so, d, do, n: list(copy_slice(s, so, d, do, n)), '(ByteArray.copySlice {0} {1} {2} {3} {4}).data')
op('ByteArray.copySliceInexact', ['Bytes', 'Idx', 'Bytes', 'Idx', 'Idx'], 'U8Arr',
   lambda s, so, d, do, n: list(copy_slice(s, so, d, do, n)), '(ByteArray.copySlice {0} {1} {2} {3} {4} false).data')
op('ByteArray.extract', ['Bytes', 'Idx', 'Idx'], 'U8Arr', lambda b, s, e: list(b[s:e]), '(ByteArray.extract {0} {1} {2}).data')
op('ByteArray.append', ['Bytes', 'Bytes'], 'U8Arr', lambda a, b: list(a + b), '(ByteArray.append {0} {1}).data')
op('ByteArray.compare', ['Bytes', 'Bytes'], 'Ord', cmp, 'compare {0} {1}')
op('ByteArray.lt', ['Bytes', 'Bytes'], 'Bool', lambda a, b: a < b, 'decide ({0} < {1})')
op('ByteArray.toUInt64LE!', ['Bytes'], 'U64', le64, 'ByteArray.toUInt64LE! {0}')
op('ByteArray.toUInt64BE!', ['Bytes'], 'U64', be64, 'ByteArray.toUInt64BE! {0}')
op('ByteArray.readLE', ['Bytes', 'Idx'], 'U64', lambda b, o: le64(b[o:o + 8]), '(ByteArray.extract {0} {1} ({1} + 8)).toUInt64LE!')
op('ByteArray.readBE', ['Bytes', 'Idx'], 'U64', lambda b, o: be64(b[o:o + 8]), '(ByteArray.extract {0} {1} ({1} + 8)).toUInt64BE!')
op('ByteArray.writeLE', ['Bytes', 'Idx', 'U64'], 'U8Arr',
   lambda b, o, v: list(copy_slice(v.to_bytes(8, 'little'), 0, b, o, 8)),
   '(ByteArray.copySlice ⟨#[{2}.toUInt8, ({2} >>> 8).toUInt8, ({2} >>> 16).toUInt8, ({2} >>> 24).toUInt8, '
   '({2} >>> 32).toUInt8, ({2} >>> 40).toUInt8, ({2} >>> 48).toUInt8, ({2} >>> 56).toUInt8]⟩ 0 {0} {1} 8).data')
op('ByteArray.foldl', ['Bytes'], 'Nat', lambda b: sum(b), 'ByteArray.foldl (fun n x => n + x.toNat) 0 {0}')
op('ByteArray.forIn', ['Bytes'], 'Nat', lambda b: arr_loop(list(b)),
   'Id.run (forIn {0} 0 (fun x s => if x = 9 then pure (ForInStep.done s) else pure (ForInStep.yield (s * 3 + x.toNat))))')

A = 'Array.'
op(A + 'size', ['NArr'], 'Nat', len, 'Array.size {0}')
op(A + 'push', ['NArr', 'Nat'], 'NArr', lambda a, v: a + [v], 'Array.push {0} {1}')
op(A + 'pop', ['NArr'], 'NArr', lambda a: a[:-1], 'Array.pop {0}')
op(A + 'get!', ['NArr', 'Idx'], 'Nat', lambda a, i: a[i] if i < len(a) else 0, '{0}[{1}]!')
op(A + 'get?', ['NArr', 'Idx'], 'OptNat', lambda a, i: a[i] if i < len(a) else None, '{0}[{1}]?')
op(A + 'getD', ['NArr', 'Idx', 'Nat'], 'Nat', lambda a, i, d: a[i] if i < len(a) else d, 'Array.getD {0} {1} {2}')
op(A + 'get', ['NArr', 'Idx'], 'Nat', lambda a, i: a[i] if i < len(a) else 77, 'if h : {1} < Array.size {0} then {0}[{1}] else 77')
op(A + 'set!', ['NArr', 'Idx', 'Nat'], 'NArr', lambda a, i, v: a[:i] + [v] + a[i + 1:] if i < len(a) else a, 'Array.set! {0} {1} {2}')
op(A + 'set', ['NArr', 'Idx', 'Nat'], 'NArr', lambda a, i, v: a[:i] + [v] + a[i + 1:] if i < len(a) else a,
   'if h : {1} < Array.size {0} then Array.set {0} {1} {2} h else {0}')
op(A + 'swap', ['NArr', 'Idx', 'Idx'], 'NArr',
   lambda a, i, j: (lambda b: (b.__setitem__(i, a[j]), b.__setitem__(j, a[i]), b)[2])(list(a)) if i < len(a) and j < len(a) else a,
   'if h : {1} < Array.size {0} ∧ {2} < Array.size {0} then Array.swap {0} {1} {2} h.1 h.2 else {0}')
op(A + 'swapIfInBounds', ['NArr', 'Idx', 'Idx'], 'NArr',
   lambda a, i, j: (lambda b: (b.__setitem__(i, a[j]), b.__setitem__(j, a[i]), b)[2])(list(a)) if i < len(a) and j < len(a) else a,
   'Array.swapIfInBounds {0} {1} {2}')
op(A + 'modify', ['NArr', 'Idx'], 'NArr', lambda a, i: a[:i] + [a[i] * 2 + 1] + a[i + 1:] if i < len(a) else a,
   'Array.modify {0} {1} (fun x => x * 2 + 1)')
op(A + 'replicate', ['Cnt', 'Nat'], 'NArr', lambda n, v: [v] * n, 'Array.replicate {0} {1}')
op(A + 'extract', ['NArr', 'Idx', 'Idx'], 'NArr', lambda a, s, e: a[s:e], 'Array.extract {0} {1} {2}')
op(A + 'foldl', ['NArr'], 'Nat', lambda a: __import__('functools').reduce(lambda s, x: s * 3 + x, a, 0),
   'Array.foldl (fun s x => s * 3 + x) 0 {0}')
op(A + 'foldr', ['NArr'], 'Nat', lambda a: __import__('functools').reduce(lambda s, x: s * 3 + x, reversed(a), 0),
   'Array.foldr (fun x s => s * 3 + x) 0 {0}')
op(A + 'map', ['NArr'], 'NArr', lambda a: [x * 2 + 1 for x in a], 'Array.map (fun x => x * 2 + 1) {0}')
op(A + 'mapIdx', ['NArr'], 'NArr', lambda a: [i * 10 + x for i, x in enumerate(a)], 'Array.mapIdx (fun i x => i * 10 + x) {0}')
op(A + 'any', ['NArr', 'Nat'], 'Bool', lambda a, k: any(x > k for x in a), 'Array.any {0} (fun x => decide (x > {1}))')
op(A + 'all', ['NArr', 'Nat'], 'Bool', lambda a, k: all(x > k for x in a), 'Array.all {0} (fun x => decide (x > {1}))')
op(A + 'mapM', ['NArr'], 'OptNArr', opt_map, 'Array.mapM (fun x => if x = 7 then none else some (x + 1)) {0}')
op(A + 'foldlM', ['NArr'], 'OptNat', opt_fold, 'Array.foldlM (fun s x => if x = 7 then none else some (s * 3 + x)) 0 {0}')
op(A + 'forIn', ['NArr'], 'Nat', arr_loop,
   'Id.run (forIn {0} 0 (fun x s => if x = 9 then pure (ForInStep.done s) else pure (ForInStep.yield (s * 3 + x))))')
op(A + 'attach', ['NArr'], 'NArr', lambda a: [x + 1 for x in a], 'Array.map (fun x => x.val + 1) (Array.attach {0})')
op(A + 'reverse', ['NArr'], 'NArr', lambda a: a[::-1], 'Array.reverse {0}')
op(A + 'append', ['NArr', 'NArr'], 'NArr', lambda a, b: a + b, 'Array.append {0} {1}')
op(A + 'eraseIdxIfInBounds', ['NArr', 'Idx'], 'NArr', lambda a, i: a[:i] + a[i + 1:] if i < len(a) else a,
   'Array.eraseIdxIfInBounds {0} {1}')
op(A + 'insertIdxIfInBounds', ['NArr', 'Idx', 'Nat'], 'NArr', lambda a, i, v: a[:i] + [v] + a[i:] if i <= len(a) else a,
   'Array.insertIdxIfInBounds {0} {1} {2}')

# ---------------------------------------------------------------- fast-engine-only table (SOPS_TABLE=x)
# The kernel cannot reduce these (well-founded recursion in splitOnAux; Slice iteration through extrinsicFix in toNat?),
# so they are compared across compiled code, the interpreter and the model only.
def split_on(s, sep):                            # String.splitOnAux, transcribed
    if sep == '': return [s]
    b = i = j = 0
    r = []
    while True:
        if at_end(s, i):
            r.append(extract(s, b, i))
            return r
        if get(s, i) == get(sep, j):
            i, j = nxt(s, i), nxt(sep, j)
            if at_end(sep, j):
                r.append(extract(s, b, i - j))
                b, j = i, 0
        else:
            i, j = nxt(s, max(i - j, 0)), 0
def is_nat(s):                                   # String.Slice.isNat
    last = False
    for c in s:
        if c == '_':
            if not last: return False
            last = False
        elif '0' <= c <= '9': last = True
        else: return False
    return last
def to_nat(s): return int(s.replace('_', '')) if is_nat(s) else None
def to_int(s):
    if s.startswith('-'):
        n = to_nat(s[1:])
        return None if n is None else -n
    return to_nat(s)
XOPS = []
XOPS.append(('String.splitOn', ['SpStr', 'SpSep'], 'StrList', split_on, 'String.splitOn {0} {1}'))
XOPS.append(('String.toNat?', ['NumStr'], 'OptNat', to_nat, 'String.toNat? {0}'))
XOPS.append(('String.toInt?', ['NumStr'], 'OptInt', to_int, 'String.toInt? {0}'))
XOPS.append(('String.isNat', ['NumStr'], 'Bool', is_nat, 'String.isNat {0}'))
XOPS.append(('String.isInt', ['NumStr'], 'Bool', lambda s: to_int(s) is not None, 'String.isInt {0}'))
import os as _os
if _os.environ.get('SOPS_TABLE') == 'x':
    OPS[:] = XOPS

# ---------------------------------------------------------------- values
CHARS = ['a', 'b', 'A', 'z', '0', ' ', '\0', '\x7f', '\x80', 'é', 'ÿ', '\u07ff', '\u0800', '€', '\ud7ff', '\ue000',
         '\uffff', '𝔸', '\U00010000', '\U0010ffff', '١', '\n', '"', '\\']
EDGE_CNAT = [0, 1, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdfff, 0xe000, 0xfffe, 0xffff,
             0x10000, 0x10ffff, 0x110000, 0x110001, 1 << 32, (1 << 32) + 97, 1 << 64]
UTF8_FRAGS = [b'a', b'\0', b'\x7f', b'\x80', b'\xbf', b'\xc0\x80', b'\xc1\xbf', b'\xc2\x80', b'\xdf\xbf', b'\xe0\x80\x80',
              b'\xe0\xa0\x80', b'\xed\x9f\xbf', b'\xed\xa0\x80', b'\xed\xbf\xbf', b'\xee\x80\x80', b'\xef\xbf\xbf',
              b'\xf0\x80\x80\x80', b'\xf0\x90\x80\x80', b'\xf4\x8f\xbf\xbf', b'\xf4\x90\x80\x80', b'\xf5\x80\x80\x80',
              b'\xff', b'\xfe', b'\xe2\x82', b'\xf0\x9d\x94', b'\xc3', 'é'.encode(), '€'.encode(), '𝔸'.encode()]


class Gen:
    def __init__(self, draw): self.draw, self.ctx = draw, {}

    def chars(self, maxlen=5):
        d = self.draw
        return ''.join(CHARS[d(len(CHARS))] for _ in range(d(maxlen + 1)))

    def string(self):
        d = self.draw
        prev = self.ctx.get('Str')
        k = d(4) if prev is not None else 0
        if k == 1: s = prev                                   # equal
        elif k == 2: s = prev[:d(len(prev) + 1)]              # prefix
        elif k == 3: s = prev + self.chars(2)                 # extension
        else: s = self.chars()
        self.ctx.setdefault('Str', s)
        return s

    def pos(self, s):
        d, n = self.draw, len(u8(s))
        bounds = sorted(starts(s)) + [n]
        mids = [i for i in range(n) if i not in starts(s)]
        k = d(5)
        if k == 0: return d(3)
        if k == 1: return bounds[d(len(bounds))]
        if k == 2 and mids: return mids[d(len(mids))]
        if k == 3: return n + d(4)
        return d(n + 3)

    def value(self, ty):
        d = self.draw
        if ty == 'Str': return self.string()
        if ty == 'Chr': return CHARS[d(len(CHARS))]
        if ty == 'NumStr':
            pool = ['0', '1', '9', '_', '-', '+', '\u0661', ' ', 'a', '0', '5', '\uff10']
            s = ''.join(pool[d(len(pool))] for _ in range(d(6)))
            return ('' if d(3) else '-') + s
        if ty in ('SpStr', 'SpSep'):
            pool = ['a', 'b', 'a', 'é', '€']
            return ''.join(pool[d(len(pool))] for _ in range(d(7 if ty == 'SpStr' else 4)))
        if ty == 'ChrList': return list(self.chars())
        if ty in ('Nat',): return [0, 1, 7, 9, 255, 256, 2 ** 32, 2 ** 64][d(8)] if d(3) == 0 else d(12)
        if ty == 'Cnt': return d(8)
        if ty == 'Idx':
            n = self.ctx.get('len', 0)
            k = d(3)
            return d(3) if k == 0 else max(n - 1 + d(3), 0) if k == 1 else d(n + 9)
        if ty == 'Pos': return self.pos(self.ctx.get('Str', ''))
        if ty == 'CNat': return EDGE_CNAT[d(len(EDGE_CNAT))] if d(2) else d(0x110100)
        if ty == 'U8': return [0, 1, 9, 0x7f, 0x80, 0xff][d(6)] if d(2) else d(256)
        if ty == 'U64': return [0, 1, 0xff, 0x0102030405060708, 2 ** 63, 2 ** 64 - 1][d(6)] if d(2) else d(2 ** 64)
        if ty == 'Utf8':
            return b''.join(UTF8_FRAGS[d(len(UTF8_FRAGS))] if d(2) else bytes([d(256)]) for _ in range(d(4)))
        if ty == 'Bytes':
            n = d(4) * 4 + d(4) if d(2) else d(10)
            b = bytes([0, 1, 2, 9, 0x7f, 0x80, 0xff][d(7)] if d(2) else d(256) for _ in range(n))
            self.ctx.setdefault('len', n)
            return b
        if ty == 'NArr':
            a = [[0, 1, 7, 9, 2 ** 64][d(5)] if d(3) == 0 else d(10) for _ in range(d(7))]
            self.ctx.setdefault('len', len(a))
            return a
        if ty == 'StrList': return [self.chars(2) for _ in range(d(4))]
        if ty == 'SS':
            s = self.chars()
            self.ctx['Str'] = s
            return (s, self.pos(s), self.pos(s))
        raise ValueError(ty)


# ---------------------------------------------------------------- rendering
def lstr_char(c, q):
    o = ord(c)
    if c in (q, '\\'): return '\\' + c
    if 0x20 <= o < 0x7f: return c
    return '\\u%04x' % o if o < 0x10000 else c
def lean_str(s): return '"' + ''.join(lstr_char(c, '"') for c in s) + '"'
def lean_chr(c): return "'" + lstr_char(c, "'") + "'"
def lean_bytes_arr(b): return '#[' + ', '.join(map(str, b)) + ']'

def lit(ty, v):
    if ty in ('Str', 'NumStr', 'SpStr', 'SpSep'): return lean_str(v)
    if ty == 'Chr': return lean_chr(v)
    if ty == 'ChrList': return '([' + ', '.join(map(lean_chr, v)) + '] : List Char)'
    if ty in ('Nat', 'Cnt', 'Idx', 'CNat'): return f'({v} : Nat)'
    if ty == 'Pos': return f'(⟨{v}⟩ : String.Pos.Raw)'
    if ty == 'Bool': return 'true' if v else 'false'
    if ty == 'U8': return f'({v} : UInt8)'
    if ty == 'U64': return f'({v} : UInt64)'
    if ty in ('Bytes', 'Utf8'): return f'(ByteArray.mk ({lean_bytes_arr(v)} : Array UInt8))'
    if ty == 'U8Arr': return f'({lean_bytes_arr(v)} : Array UInt8)'
    if ty == 'NArr': return '(#[' + ', '.join(map(str, v)) + '] : Array Nat)'
    if ty == 'StrList': return '([' + ', '.join(map(lean_str, v)) + '] : List String)'
    if ty == 'SS': return f'(⟨{lean_str(v[0])}, ⟨{v[1]}⟩, ⟨{v[2]}⟩⟩ : Substring.Raw)'
    if ty == 'Ord': return {-1: 'Ordering.lt', 0: 'Ordering.eq', 1: 'Ordering.gt'}[v]
    if ty == 'OptChr': return '(none : Option Char)' if v is None else f'(some {lean_chr(v)} : Option Char)'
    if ty == 'OptStr': return '(none : Option String)' if v is None else f'(some {lean_str(v)} : Option String)'
    if ty == 'OptNat': return '(none : Option Nat)' if v is None else f'(some {v} : Option Nat)'
    if ty == 'OptInt': return '(none : Option Int)' if v is None else f'(some ({v}) : Option Int)'
    if ty == 'OptNArr': return '(none : Option (Array Nat))' if v is None else f'(some {lit("NArr", v)} : Option (Array Nat))'
    raise ValueError(ty)

def cps(s): return '.'.join(str(ord(c)) for c in s)
def enc(ty, v):
    """one whitespace-free token per value"""
    if ty in ('Str', 'NumStr', 'SpStr', 'SpSep'): return 's' + cps(v)
    if ty == 'Chr': return str(ord(v))
    if ty == 'ChrList': return 's' + cps(''.join(v))
    if ty in ('Nat', 'Cnt', 'Idx', 'CNat', 'Pos', 'U8', 'U64', 'Int'): return str(v)
    if ty == 'Bool': return 'true' if v else 'false'
    if ty in ('Bytes', 'Utf8'): return 'b' + bytes(v).hex()
    if ty in ('U8Arr', 'NArr'): return 'a' + '.'.join(map(str, v))
    if ty == 'StrList': return 'l' + ','.join('s' + cps(x) for x in v)
    if ty == 'SS': return f'u{v[1]}:{v[2]}:{cps(v[0])}'
    if ty == 'Ord': return {-1: 'lt', 0: 'eq', 1: 'gt'}[v]
    if ty in ('OptChr', 'OptStr', 'OptNat', 'OptNArr', 'OptInt'):
        return 'n' if v is None else 'y' + enc({'OptChr': 'Chr', 'OptStr': 'Str', 'OptNat': 'Nat', 'OptNArr': 'NArr', 'OptInt': 'Int'}[ty], v)
    raise ValueError(ty)

def norm(ty, v):
    """make a model result comparable (bytes -> list)"""
    return list(v) if ty == 'U8Arr' else v

def mutate(ty, v, draw):
    """a wrong expected value of the same type"""
    if ty in ('Nat', 'U8', 'U64'): return (v + 1) % (256 if ty == 'U8' else 2 ** 64 if ty == 'U64' else 2 ** 80)
    if ty == 'Bool': return not v
    if ty == 'Str': return v + 'a' if draw(2) else v[:-1] if v else 'é'
    if ty == 'Chr': return 'b' if v != 'b' else 'é'
    if ty == 'ChrList': return v + ['a']
    if ty in ('U8Arr', 'NArr'): return v + [0] if draw(2) or not v else v[:-1]
    if ty == 'StrList': return v + [''] if draw(2) or not v else v[:-1]
    if ty == 'Ord': return (v + 2) % 3 - 1
    if ty in ('OptChr', 'OptStr', 'OptNat', 'OptNArr', 'OptInt'): return None if v is not None else {'OptChr': 'a', 'OptStr': '', 'OptNat': 0, 'OptNArr': [], 'OptInt': 0}[ty]
    raise ValueError(ty)

def prop(tmpl, args, vals, res, want):
    expr = tmpl.format(*[lit(t, v) for t, v in zip(args, vals)])
    return f'({expr}) = {lit(res, want)}'

def case(draw):
    name, args, res, f, tmpl = OPS[draw(len(OPS))]
    g = Gen(draw)
    vals = [g.value(t) for t in args]
    want = norm(res, f(*vals))
    if draw(8) == 0:
        want = mutate(res, want, draw)
    return name, args, res, vals, want, tmpl

def gen():
    for line in sys.stdin:
        r = json.loads(line)
        ch, rnd, drawn = r['choices'], random.Random(r['seed']), []
        def draw(n):
            k = len(drawn)
            v = min(ch[k], n - 1) if k < len(ch) else (rnd.randrange(n) if r['seed'] is not None else 0)
            drawn.append(v)
            return v
        name, args, res, vals, want, tmpl = case(draw)
        inp = ' '.join([name, *(enc(t, v) for t, v in zip(args, vals)), enc(res, want)])
        print(json.dumps(dict(id=r['id'], prop=prop(tmpl, args, vals, res, want), input=inp, choices=drawn)))

# ---------------------------------------------------------------- compiled engine
PARSE = {'Str': 'pStr', 'Chr': 'pChr', 'ChrList': 'pChrList', 'Nat': 'pNat', 'Cnt': 'pNat', 'Idx': 'pNat', 'CNat': 'pNat',
         'Pos': 'pPos', 'Bool': 'pBool', 'U8': 'pU8', 'U64': 'pU64', 'Bytes': 'pBytes', 'Utf8': 'pBytes',
         'U8Arr': 'pU8Arr', 'NArr': 'pNArr', 'StrList': 'pStrList', 'SS': 'pSS', 'Ord': 'pOrd',
         'OptChr': '(pOpt pChr)', 'OptInt': '(pOpt pInt)', 'NumStr': 'pStr', 'SpStr': 'pStr', 'SpSep': 'pStr', 'OptStr': '(pOpt pStr)', 'OptNat': '(pOpt pNat)', 'OptNArr': '(pOpt pNArr)'}
TYPE = {'Str': 'String', 'Chr': 'Char', 'ChrList': 'List Char', 'Nat': 'Nat', 'Pos': 'String.Pos.Raw', 'Bool': 'Bool',
        'U8': 'UInt8', 'U64': 'UInt64', 'U8Arr': 'Array UInt8', 'NArr': 'Array Nat', 'Ord': 'Ordering',
        'OptChr': 'Option Char', 'OptInt': 'Option Int', 'StrList': 'List String', 'ChrList': 'List Char', 'OptStr': 'Option String', 'OptNat': 'Option Nat', 'OptNArr': 'Option (Array Nat)'}

PRELUDE = r'''
def tail (t : String) : List Char := t.toList.drop 1
def pNat (t : String) : Nat := t.toNat!
def pCps (cs : List Char) : List Char :=
  if cs.isEmpty then [] else ((String.ofList cs).splitOn ".").map (fun x => Char.ofNat x.toNat!)
def pStr (t : String) : String := String.ofList (pCps (tail t))
def pChrList (t : String) : List Char := pCps (tail t)
def pChr (t : String) : Char := Char.ofNat t.toNat!
def pInt (t : String) : Int := if t.startsWith "-" then -((String.ofList (tail t)).toNat! : Int) else (t.toNat! : Int)
def pPos (t : String) : String.Pos.Raw := ⟨t.toNat!⟩
def pBool (t : String) : Bool := t == "true"
def pU8 (t : String) : UInt8 := UInt8.ofNat t.toNat!
def pU64 (t : String) : UInt64 := UInt64.ofNat t.toNat!
def hexv (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def pHex : List Char → List UInt8
  | a :: b :: r => UInt8.ofNat (hexv a * 16 + hexv b) :: pHex r
  | _ => []
def pBytes (t : String) : ByteArray := ⟨(pHex (tail t)).toArray⟩
def pNums (t : String) : List Nat :=
  let cs := tail t
  if cs.isEmpty then [] else ((String.ofList cs).splitOn ".").map String.toNat!
def pU8Arr (t : String) : Array UInt8 := ((pNums t).map UInt8.ofNat).toArray
def pNArr (t : String) : Array Nat := (pNums t).toArray
def pStrList (t : String) : List String :=
  let cs := tail t
  if cs.isEmpty then [] else ((String.ofList cs).splitOn ",").map pStr
def pSS (t : String) : Substring.Raw :=
  match (String.ofList (tail t)).splitOn ":" with
  | [b, e, s] => ⟨pStr ("s" ++ s), ⟨b.toNat!⟩, ⟨e.toNat!⟩⟩
  | _ => ⟨"", 0, 0⟩
def pOrd (t : String) : Ordering := if t == "lt" then .lt else if t == "eq" then .eq else .gt
def pOpt {α} (p : String → α) (t : String) : Option α :=
  if t == "n" then none else some (p (String.ofList (tail t)))
def arg (ws : Array String) (i : Nat) : String := ws.getD i ""
'''

def main_lean():
    out = [PRELUDE]
    for k, (name, args, res, f, tmpl) in enumerate(OPS):
        lets = [f'  let x{i} := {PARSE[t]} (arg ws {i + 1})' for i, t in enumerate(args)]
        expr = tmpl.format(*[f'x{i}' for i in range(len(args))])
        out += [f'def op{k} (ws : Array String) : Bool := Id.run do'] + lets + [
            f'  let want : {TYPE[res]} := {PARSE[res]} (arg ws {len(args) + 1})',
            f'  let got : {TYPE[res]} := (\n    {expr})',
            '  return decide (got = want)', '']
    out += ['def check (ws : Array String) : Option Bool :=', '  match ws.getD 0 "" with']
    out += [f'  | "{name}" => some (op{k} ws)' for k, (name, *_ ) in enumerate(OPS)]
    out += ['  | _ => none', '',
            'def main : IO Unit := do',
            '  let stdin ← IO.getStdin',
            '  let out ← IO.getStdout',
            '  repeat',
            '    let line ← stdin.getLine',
            '    if line.isEmpty then break',
            "    match (String.ofList (line.toList.filter (· != '\\n'))).splitOn \"\\t\" with",
            '    | [name, input] =>',
            '      match check (input.splitOn " ").toArray with',
            '      | some b => out.putStrLn s!"{name} {b}"',
            '      | none => pure ()',
            '    | _ => pure ()']
    print('\n'.join(out))


if __name__ == '__main__':
    {'gen': gen, 'main': main_lean}[sys.argv[1]]()


# ---------------------------------------------------------------- decoding tokens back to values (engines, kernels.py)
def uncps(t): return ''.join(chr(int(x)) for x in t.split('.')) if t else ''
def decode(ty, t):
    if ty in ('Str', 'NumStr', 'SpStr', 'SpSep'): return uncps(t[1:])
    if ty == 'ChrList': return list(uncps(t[1:]))
    if ty == 'Chr': return chr(int(t))
    if ty in ('Nat', 'Cnt', 'Idx', 'CNat', 'Pos', 'U8', 'U64', 'Int'): return int(t)
    if ty == 'Bool': return t == 'true'
    if ty in ('Bytes', 'Utf8'): return bytes.fromhex(t[1:])
    if ty in ('U8Arr', 'NArr'): return [int(x) for x in t[1:].split('.')] if t[1:] else []
    if ty == 'StrList': return [uncps(x[1:]) for x in t[1:].split(',')] if t[1:] else []
    if ty == 'SS':
        b, e, s = t[1:].split(':')
        return (uncps(s), int(b), int(e))
    if ty == 'Ord': return {'lt': -1, 'eq': 0, 'gt': 1}[t]
    if ty in ('OptChr', 'OptStr', 'OptNat', 'OptNArr', 'OptInt'):
        return None if t == 'n' else decode({'OptChr': 'Chr', 'OptStr': 'Str', 'OptNat': 'Nat', 'OptNArr': 'NArr', 'OptInt': 'Int'}[ty], t[1:])
    raise ValueError(ty)
_ARGS = {name: args for name, args, *_ in OPS}
def decode_args(op, toks): return [decode(t, x) for t, x in zip(_ARGS[op], toks)]

===== FILE strsweep/impl.py =====
"""Compiled engine (inputs read at run time) as the implementation; also logs the Python model's verdict on each case
next to the compiled one (to MODEL_LOG), so ledger.py can flag model bugs."""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sops
table = {name: (args, res, f) for name, args, res, f, _ in sops.OPS}
lines = sys.stdin.read()
out = subprocess.run([sys.argv[1]], input=lines, capture_output=True, text=True, check=True).stdout
got = dict(l.split() for l in out.splitlines())
with open(os.environ["MODEL_LOG"], "a") as log:
    for l in lines.splitlines():
        name, inp = l.split("\t")
        op, *toks = inp.split(" ")
        args, res, f = table[op]
        # the expected token is the model's answer, maybe mutated; re-run the model and compare encodings
        vals = sops.decode_args(op, toks[:len(args)])
        model = sops.enc(res, sops.norm(res, f(*vals))) == toks[len(args)]
        log.write(f"{name} {op} model={str(model).lower()} compiled={got.get(name)}\n")
sys.stdout.write(out)

===== FILE strsweep/impl_lit.py =====
"""Compiled engine with every case's literals in the source, so the compiler may fold constants. The cases are rebuilt
from their input tokens; the proposition is the same text the kernel sees."""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sops
proj = sys.argv[1]
table = {name: (args, res, tmpl) for name, args, res, _, tmpl in sops.OPS}
rows = []
for l in sys.stdin.read().splitlines():
    name, inp = l.split("\t")
    op, *toks = inp.split(" ")
    args, res, tmpl = table[op]
    vals = sops.decode_args(op, toks[:len(args)])
    want = sops.decode(res, toks[len(args)])
    rows.append((name, sops.prop(tmpl, args, vals, res, want)))
src = [f'def c{i} : Bool := decide ({p})' for i, (_, p) in enumerate(rows)]
chunks = [list(enumerate(rows))[k:k + 50] for k in range(0, len(rows), 50)]
for j, ch in enumerate(chunks):
    src += [f'def p{j} : IO Unit := do'] + [f'  IO.println s!"{n} {{c{i}}}"' for i, (n, _) in ch]
src += ['def main : IO Unit := do'] + [f'  p{j}' for j in range(len(chunks))] + (['  pure ()'] if not chunks else [])
open(os.path.join(proj, "Main.lean"), "w").write("\n".join(src) + "\n")
b = subprocess.run(["lake", "build", "engine"], cwd=proj, capture_output=True, text=True)
if b.returncode:
    sys.exit(b.stdout[-3000:])
sys.stdout.write(subprocess.run([os.path.join(proj, ".lake/build/bin/engine")], capture_output=True, text=True,
                                check=True).stdout)

===== FILE strsweep/kernels.py =====
"""Cross-kernel check of a sweep: rebuild its cases from the seeds, state each as `decide P = b := by decide +kernel`
with b the model's answer (which every engine agreed on), and write a project for `lake check --paranoid`.

kernels.py OUT_DIR SEED:EXAMPLES [SEED:EXAMPLES...]
"""
import io, json, os, sys, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sops

out, runs = sys.argv[1], [tuple(map(int, a.split(':'))) for a in sys.argv[2:]]
table = {name: (args, res, f) for name, args, res, f, _ in sops.OPS}
seen, thms = set(), []
for seed, n in runs:
    reqs = ''.join(json.dumps(dict(id=k, seed=seed * 1_000_003 + k, choices=[])) + '\n' for k in range(n))
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        sys.stdin = io.StringIO(reqs)
        sops.gen()
    for line in buf.getvalue().splitlines():
        c = json.loads(line)
        if c['prop'] in seen:
            continue
        seen.add(c['prop'])
        op, *toks = c['input'].split(' ')
        args, res, f = table[op]
        truth = sops.enc(res, sops.norm(res, f(*sops.decode_args(op, toks[:len(args)])))) == toks[len(args)]
        thms.append(f'theorem k{len(thms)} : decide ({c["prop"]}) = {str(truth).lower()} := by decide +kernel')

os.makedirs(os.path.join(out, 'Sweep'), exist_ok=True)
mods = [thms[i:i + 2000] for i in range(0, len(thms), 2000)]
for i, m in enumerate(mods):
    open(os.path.join(out, 'Sweep', f'M{i}.lean'), 'w').write('set_option maxRecDepth 100000\n' + '\n'.join(m) + '\n')
open(os.path.join(out, 'Sweep.lean'), 'w').write(''.join(f'import Sweep.M{i}\n' for i in range(len(mods))))
open(os.path.join(out, 'lakefile.toml'), 'w').write('name = "sweep"\ndefaultTargets = ["Sweep"]\n[[lean_lib]]\nname = "Sweep"\n')
open(os.path.join(out, 'lean-toolchain'), 'w').write('leanprover/lean4:v4.36.0\n')
print(len(thms), 'theorems in', len(mods), 'modules')

===== FILE strsweep/ledger.py =====
"""Findings ledger: every sweep run and kernel check, and every disagreement, classified by which engine is out of line.

ledger.py RUNS_DIR > FINDINGS.md

Classes (engines: kernel, interpreter, compiled, Python model):
  compiled-or-interpreter  the two fast Lean engines differ; the kernel says which is wrong
  kernel-vs-all            every other engine agrees and the kernel does not: a suspected kernel bug
  model                    every Lean engine agrees and the model does not: a bug in the model, not in Lean
  cross-kernel             a second kernel rejects what Lean's kernel accepted, or the reverse
"""
import glob, json, os, re, sys

d = sys.argv[1]
rows, findings = [], []
for path in sorted(glob.glob(os.path.join(d, '*.json'))):
    r = json.load(open(path))
    run = os.path.basename(path)[:-5]
    rows.append((run, r['cases'], r['false'], len(r['disagreements']), len(r['sampled']),
                 sum(s['kernel'] != 'accepted' for s in r['sampled'])))
    for x in r['disagreements']:
        findings.append((run, x['name'], 'compiled-or-interpreter',
                         f"impl {x['impl']}, eval {x['eval']}, kernel {x['kernel']} ({x['right']} right)",
                         x.get('shrunk', {}).get('prop', '')))
    for s in r['sampled']:
        if s['kernel'] != 'accepted':
            findings.append((run, s['name'], 'kernel-vs-all', f"both said {s['value']}, kernel {s['kernel']}", ''))
nmodel = 0
for path in sorted(glob.glob(os.path.join(d, 'model.*.log'))):
    for line in open(path):
        name, op, m, c = line.split()
        nmodel += 1
        if m.split('=')[1] != c.split('=')[1]:
            findings.append((os.path.basename(path), name, 'model', f'{op}: {m} {c}', ''))
rows.append(('model logs', nmodel, '-', '-', '-', '-'))
for path in sorted(glob.glob(os.path.join(d, 'kernels*.log'))):
    text = open(path).read()
    for checker, verdict in re.findall(r'^(.*?) kernel (accepts|rejects) the solution', text, re.M):
        if verdict != 'accepts':
            findings.append((os.path.basename(path), '-', 'cross-kernel', f'{checker} rejects', ''))
    acc = re.findall(r'^(.*?) kernel accepts the solution', text, re.M)
    rows.append((os.path.basename(path), '-', '-', '-', '-', f"{len(acc)} kernels accept: {', '.join(acc)}"))

print('# Evaluator-vs-kernel sweep (strings, chars, bytes, arrays): findings\n')
print('| Run | Cases | False | Disagreements | Kernel-judged | Kernel rejections |')
print('|---|---|---|---|---|---|')
tot = [0, 0, 0, 0, 0]
for r in rows:
    print('| ' + ' | '.join(map(str, r)) + ' |')
    if r[0].startswith(('rt.', 'lit.', 'x.')):
        for i in range(5):
            tot[i] += r[i + 1]
print('| **total (rt + lit + x runs)** | ' + ' | '.join(map(str, tot)) + ' |')
print(f'\n## Findings ({len(findings)})\n')
if not findings:
    print('None.')
for f in findings:
    print(f'- **{f[2]}** {f[0]} `{f[1]}`: {f[3]}' + (f'; smallest: `{f[4]}`' if f[4] else ''))

===== FILE strsweep/sweep.sh =====
#!/bin/bash
# sweep.sh SEED: one 2000-case run through the runtime engine (kernel judges every case) and the literal engine.
set -u
export PATH=$HOME/.elan/bin:$PATH LEAN_BACKTRACE=0
cd "$(dirname "$0")"
s=$1
mkdir -p runs lits/$s
[ -f lits/$s/lakefile.toml ] || { cp lit/lean-toolchain lits/$s/; printf 'name = "lit%s"\n[[lean_exe]]\nname = "engine"\nroot = "Main"\n' $s > lits/$s/lakefile.toml; }
MODEL_LOG=$PWD/runs/model.$s.log python3 /home/user/formal-math/tools/lean_diff.py rt --generate "python3 sops.py gen" \
  --examples 2000 --seed $s --kernel-sample 100000 --header Header.lean --json runs/rt.$s.json \
  -- python3 impl.py rt/.lake/build/bin/engine > runs/rt.$s.out 2>&1; echo "rt $s exit $?" >> runs/status
python3 /home/user/formal-math/tools/lean_diff.py rt --generate "python3 sops.py gen" \
  --examples 2000 --seed $s --kernel-sample 0 --header Header.lean --json runs/lit.$s.json \
  -- python3 impl_lit.py lits/$s > runs/lit.$s.out 2>&1; echo "lit $s exit $?" >> runs/status

===== FILE strsweep/sweepx.sh =====
#!/bin/bash
# sweepx.sh SEED: the fast-engine-only table (kernel cannot reduce these): runtime engine + model, then literal engine.
set -u
export PATH=$HOME/.elan/bin:$PATH LEAN_BACKTRACE=0 SOPS_TABLE=x
cd "$(dirname "$0")"
s=$1
mkdir -p runs lits/x$s
[ -f lits/x$s/lakefile.toml ] || { cp lit/lean-toolchain lits/x$s/; printf 'name = "litx%s"\n[[lean_exe]]\nname = "engine"\nroot = "Main"\n' $s > lits/x$s/lakefile.toml; }
MODEL_LOG=$PWD/runs/model.x$s.log python3 /home/user/formal-math/tools/lean_diff.py rt --generate "python3 sops.py gen" \
  --examples 2000 --seed $s --kernel-sample 0 --header Header.lean --json runs/x.rt.$s.json \
  -- python3 impl.py rtx/.lake/build/bin/engine > runs/x.rt.$s.out 2>&1; echo "xrt $s exit $?" >> runs/status
python3 /home/user/formal-math/tools/lean_diff.py rt --generate "python3 sops.py gen" \
  --examples 2000 --seed $s --kernel-sample 0 --header Header.lean --json runs/x.lit.$s.json \
  -- python3 impl_lit.py lits/x$s > runs/x.lit.$s.out 2>&1; echo "xlit $s exit $?" >> runs/status

Header.lean is one line: `set_option maxRecDepth 100000`. The `rt/`, `rtx/` and `lit*/` projects are a lakefile.toml with `[[lean_exe]] name = "engine" root = "Main"`, and lean-toolchain v4.36.0. rt/Main.lean is `python3 sops.py main`; rtx/Main.lean is `SOPS_TABLE=x python3 sops.py main`.
