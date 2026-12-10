"""Compiled twin of kernel-oriented Lean definitions: evaluate them at native speed.

    python3 tools/lean_twin.py FILE OUT_DIR [--eval EXPR ...] [--check]

Code written for `decide +kernel` often uses raw recursors (`Bool.rec`, `List.rec`, `Nat.rec`, a structure's `.rec`), which the
compiler rejects, and continuation-passing style, on which `#eval` in the interpreter aborts with "deep recursion was detected
at 'interpreter'" even with `--tstack`. The twin keeps the definitions (drops theorem, lemma, example, `#` commands, `attribute`, and any
`--drop NAME`), removes `noncomputable` (such code is marked so only because of the recursors), replaces each `X.rec (motive := M)` by a compiled `X.twinRec` with the same
argument order, compiles with `lean -c` and `leanc`, and prints `EXPR = VALUE` for each `--eval`.

  Bool.twinRec f t b       @[macro_inline], so only the chosen branch is evaluated, as in the kernel
  List.twinRec nil cons l  structural recursion
  Nat.twinRec zero succ n  a loop, no stack growth in n
  X.twinRec mk t           X.casesOn t mk, for a structure X (non-recursive, one constructor)

  Nat.twinCases / List.twinCases  when the step ignores the recursive result (`fun m _ => ...`): a case split,
                           @[macro_inline], so the step runs once, as in the kernel (`st n f := Nat.rec (f 0) (fun m _ => f (m+1)) n`)

The helpers have a non-dependent motive. A dependent one fails to elaborate in the twin, loudly. Where the step does use the
recursive result, `List.twinRec` / `Nat.twinRec` compute it eagerly where the kernel is lazy: same values, possibly more work. Only imports from
`Init`, `Std` and `Lean` are supported, since the twin is linked against the toolchain's own libraries. The toolchain is the one
elan selects for FILE's folder.

`--check` checks every printed value with the kernel: it writes OUT_DIR/Check.lean, the original file followed by
`example : (EXPR) = (VALUE) := by decide +kernel` for each EXPR, and runs `lean` on it.
"""
import argparse
import pathlib
import re
import subprocess
import sys
import time

CORE = {"Init", "Std", "Lean"}
START = re.compile(r"^(?:@\[|/--|private\b|protected\b|noncomputable\b|partial\b|unsafe\b|nonrec\b|public\b|def\b|theorem\b|lemma\b|"
                   r"example\b|abbrev\b|instance\b|structure\b|class\b|inductive\b|namespace\b|section\b|end\b|open\b|variable\b|"
                   r"universe\b|set_option\b|attribute\b|#\w|mutual\b|import\b|macro\b|syntax\b|notation\b|infix|prefix\b|postfix\b|"
                   r"deriving\b|opaque\b|axiom\b|elab\b|macro_rules\b|initialization\b)")
MODS = re.compile(r"^(?:(?:/--(?:(?!-/).)*-/)|(?:@\[[^\]]*\])|private|protected|partial|unsafe|nonrec|public|\s)+", re.S)
DROP = re.compile(r"^(?:theorem|lemma|example|attribute|#\w+)\b")
REC = re.compile(r"(@?)(?<![\w.'])((?:[A-Za-z_][\w']*\.)*[A-Za-z_][\w']*)\.rec\b")
BUILTIN = {"Bool", "List", "Nat"}

PRELUDE = """universe twinU twinV

@[macro_inline] def Bool.twinRec {β : Sort twinU} (f t : β) (b : Bool) : β :=
  match b with
  | false => f
  | true => t

def List.twinRec {α : Type twinV} {β : Sort twinU} (nil : β) (cons : α → List α → β → β) : List α → β
  | [] => nil
  | x :: xs => cons x xs (List.twinRec nil cons xs)

def Nat.twinRecGo {β : Sort twinU} (succ : Nat → β → β) (n i : Nat) (acc : β) : β :=
  if i < n then Nat.twinRecGo succ n (i + 1) (succ i acc) else acc
termination_by n - i

@[inline] def Nat.twinRec {β : Sort twinU} (zero : β) (succ : Nat → β → β) (n : Nat) : β :=
  Nat.twinRecGo succ n 0 zero

@[macro_inline] def Nat.twinCases {β : Sort twinU} (zero : β) (succ : Nat → β) (n : Nat) : β :=
  match n with
  | 0 => zero
  | m + 1 => succ m

@[macro_inline] def List.twinCases {α : Type twinV} {β : Sort twinU} (nil : β) (cons : α → List α → β) (l : List α) : β :=
  match l with
  | [] => nil
  | x :: xs => cons x xs
"""


def struct_helper(x):
    return f"\n@[macro_inline] def {x}.twinRec {{β : Sort twinU}} (mk : _) (t : {x}) := {x}.casesOn (motive := fun _ => β) t mk\n"


def blocks(src):
    """Top-level commands: a block starts at a column-0 command keyword outside comments; docstrings and attributes stay with the
    declaration they precede."""
    out, cur, depth = [], [], 0
    for line in src.splitlines(keepends=True):
        prefix_only = cur and MODS.fullmatch("".join(cur).strip() + " ")
        if depth == 0 and START.match(line) and cur and not prefix_only:
            out.append("".join(cur))
            cur = []
        cur.append(line)
        depth = max(0, depth + len(re.findall(r"/-", line)) - len(re.findall(r"-/", line)))
    if cur:
        out.append("".join(cur))
    return out


def head(block):
    """The block's keyword line with docstring, attributes and visibility modifiers removed, and comment lines skipped."""
    body = "\n".join(line for line in block.splitlines() if not line.lstrip().startswith("--"))
    return MODS.sub("", body, count=1).lstrip()


def drop_motive(text, i):
    """If `(motive := ...)` follows position i (after whitespace), return the index after its balanced closing paren."""
    j = i
    while j < len(text) and text[j].isspace():
        j += 1
    if not re.match(r"\(\s*motive\s*:=", text[j:]):
        return i
    depth = 0
    for k in range(j, len(text)):
        depth += {"(": 1, ")": -1}.get(text[k], 0)
        if depth == 0:
            return k + 1
    sys.exit(f"unbalanced (motive := ...) at offset {j}")


def arg_end(text, i):
    """The index after the argument starting at or after i: a balanced (...)/[...]/{...} group, or one token."""
    while i < len(text) and text[i].isspace():
        i += 1
    if i < len(text) and text[i] in "([{":
        depth = 0
        for k in range(i, len(text)):
            depth += 1 if text[k] in "([{" else -1 if text[k] in ")]}" else 0
            if depth == 0:
                return k + 1
        sys.exit(f"unbalanced argument at offset {i}")
    m = re.match(r"[^\s()\[\]{}]+", text[i:])
    return i + (m.end() if m else 0)


def lazy_cases(text):
    """`Nat.twinRec z (fun m _ => b) n` → `Nat.twinCases z (fun m => b) n`, and `List.twinRec z (fun x xs _ => b) l` likewise:
    a step that ignores the recursive result needs only a case split. The kernel then evaluates just the chosen branch;
    computing the ignored result eagerly would cost n evaluations of the step (or loop for ever on a large n)."""
    for name, names in (("Nat", 1), ("List", 2)):
        out, pos, key = [], 0, f"{name}.twinRec"
        while (i := text.find(key, pos)) >= 0:
            if i and (text[i - 1].isalnum() or text[i - 1] in "_.'"):
                out.append(text[pos:i + len(key)])
                pos = i + len(key)
                continue
            k = arg_end(text, i + len(key))
            while k < len(text) and text[k].isspace():
                k += 1
            m = re.match(rf"\(fun\s+((?:[A-Za-z_][\w']*\s+){{{names}}})_\s*=>", text[k:])
            if m:
                out += [text[pos:i], f"{name}.twinCases", text[i + len(key):k], f"(fun {m[1]}=>"]
                pos = k + m.end()
            else:
                out.append(text[pos:i + len(key)])
                pos = i + len(key)
        text = "".join(out + [text[pos:]])
    return text


def rewrite(block, used):
    out, pos = [], 0
    for m in REC.finditer(block):
        if m.start() < pos:
            continue
        if m[1]:
            sys.exit(f"explicit @{m[2]}.rec is not supported: the motive is positional; use named (motive := ...)")
        used.add(m[2])
        out += [block[pos:m.start()], f"{m[2]}.twinRec"]
        pos = drop_motive(block, m.end())
    return lazy_cases("".join(out + [block[pos:]]))


def strip_noncomputable(block):
    return re.sub(r"^((?:/--.*?-/\s*)?(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)?)noncomputable\s+(?!section)", r"\1", block, count=1,
                  flags=re.S)


def decl_name(h):
    m = re.match(r"(?:noncomputable\s+)?(?:def|abbrev|instance|structure|inductive|class|opaque)\s+([^\s:({\[]+)", h)
    return m[1] if m else None


def make_twin(src, drop=()):
    kept, used, imports = [], set(), []
    for b in blocks(src):
        h = head(b)
        if h.startswith("import"):
            mods = h.split()[1:]
            if bad := [x for x in mods if x.split(".")[0] not in CORE]:
                sys.exit(f"import of {bad}: only Init, Std and Lean can be linked into the twin")
            imports.append(b)
        elif re.match(r"noncomputable\s+section\b", h):
            kept.append(b.replace("noncomputable", "", 1))
        elif not DROP.match(h) and decl_name(h) not in drop:
            kept.append(rewrite(strip_noncomputable(b), used))
    structs = sorted(used - BUILTIN)
    for x in list(structs):
        for i, b in enumerate(kept):
            if re.match(rf"structure\s+{re.escape(x.split('.')[-1])}\b", head(b)):
                kept[i] = b.rstrip("\n") + "\n" + struct_helper(x)
                structs.remove(x)
                break
    prelude = PRELUDE + "".join(struct_helper(x) for x in structs)
    return "".join(imports) + "\n" + prelude + "\n" + "".join(kept)


def run(cmd, cwd):
    r = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if r.returncode:
        sys.exit(f"failed: {' '.join(map(str, cmd))}\n{r.stdout[-3000:]}{r.stderr[-3000:]}")
    return r.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("file", type=pathlib.Path)
    ap.add_argument("out", type=pathlib.Path)
    ap.add_argument("--eval", action="append", default=[], metavar="EXPR")
    ap.add_argument("--drop", action="append", default=[], metavar="NAME", help="also leave out this declaration")
    ap.add_argument("--check", action="store_true", help="check each value by decide +kernel on the original file")
    a = ap.parse_args()
    src_path, out = a.file.resolve(), a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    bindir = pathlib.Path(run(["lean", "--print-prefix"], src_path.parent).strip()) / "bin"
    src = src_path.read_text()
    main_def = "\ndef main : IO Unit := do\n" + "".join(f"  IO.println ((repr ({e})).pretty 1000000)\n" for e in a.eval)
    if not a.eval:
        main_def += "  pure ()\n"
    (out / "Twin.lean").write_text(make_twin(src, a.drop) + main_def)
    run([bindir / "lean", "-c", "Twin.c", "Twin.lean"], out)
    run([bindir / "leanc", "-O3", "Twin.c", "-o", "twin"], out)
    t = time.perf_counter()
    values = run([out / "twin"], out).splitlines()
    print(f"-- {len(a.eval)} evaluations in {time.perf_counter() - t:.3f} s (native, including process start)", file=sys.stderr)
    if len(values) != len(a.eval):
        sys.exit(f"expected {len(a.eval)} values, got {len(values)}")
    for e, v in zip(a.eval, values):
        print(f"{e} = {v}")
    if a.check and a.eval:
        checks = "".join(f"\nexample : ({e}) = ({v}) := by decide +kernel\n" for e, v in zip(a.eval, values))
        body = "".join(b for b in blocks(src) if not re.match(r"#(eval|reduce)\b", head(b)))
        (out / "Check.lean").write_text(body.rstrip("\n") + "\n" + checks)
        run([bindir / "lean", "Check.lean"], out)
        print(f"-- kernel agrees on all {len(values)} values", file=sys.stderr)


if __name__ == "__main__":
    main()
