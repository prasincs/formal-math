"""Engine: Part 1 cases compiled natively (header + one Bool def per case), run as an executable.
impl_lit1.py PROJECT CASES.jsonl"""
import json, os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
proj, cases = sys.argv[1], {c['name']: c['prop'] for c in map(json.loads, open(sys.argv[2]))}
rows = [(n, cases[n]) for n in (l.split('\t')[0] for l in sys.stdin.read().splitlines() if l)]
src = [open(os.path.join(here, 'header.lean')).read()] + [f'def c{i} : Bool := decide ({p})' for i, (_, p) in enumerate(rows)]
chunks = [list(enumerate(rows))[k:k + 50] for k in range(0, len(rows), 50)]
for j, ch in enumerate(chunks):
    src += [f'def p{j} : IO Unit := do'] + [f'  IO.println s!"{n} {{c{i}}}"' for i, (n, _) in ch]
src += ['def main : IO Unit := do'] + [f'  p{j}' for j in range(len(chunks))] + (['  pure ()'] if not chunks else [])
open(os.path.join(proj, 'Main.lean'), 'w').write('\n'.join(src) + '\n')
b = subprocess.run(['lake', 'build', 'engine'], cwd=proj, capture_output=True, text=True)
if b.returncode:
    sys.exit(b.stdout[-3000:])
sys.stdout.write(subprocess.run([os.path.join(proj, '.lake/build/bin/engine')], capture_output=True, text=True, check=True).stdout)
