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
