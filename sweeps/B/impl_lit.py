"""Engine: every case compiled natively as a closed term with its literals, so the compiler may fold it.
impl_lit.py PROJECT (reads lean_diff's name<TAB>input lines; the prop is rebuilt from the input by ops.prop)"""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ops
proj = sys.argv[1]
rows = [(n, ops.prop(i)) for n, i in (l.split('\t') for l in sys.stdin.read().splitlines() if l)]
src = [f'def c{i} : Bool := decide ({p})' for i, (_, p) in enumerate(rows)]
chunks = [list(enumerate(rows))[k:k + 100] for k in range(0, len(rows), 100)]
for j, ch in enumerate(chunks):
    src += [f'def p{j} : IO Unit := do'] + [f'  IO.println s!"{n} {{c{i}}}"' for i, (n, _) in ch]
src += ['def main : IO Unit := do'] + [f'  p{j}' for j in range(len(chunks))] + (['  pure ()'] if not chunks else [])
open(os.path.join(proj, 'Main.lean'), 'w').write('\n'.join(src) + '\n')
b = subprocess.run(['lake', 'build', 'engine'], cwd=proj, capture_output=True, text=True)
if b.returncode:
    sys.exit(b.stdout[-2000:])
sys.stdout.write(subprocess.run([os.path.join(proj, '.lake/build/bin/engine')], capture_output=True, text=True, check=True).stdout)
