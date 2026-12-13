"""Part 1: entries.tsv (entry<TAB>expr) -> values by the interpreter -> cases.jsonl (a true and a negated case each).
Expressions that do not elaborate or evaluate are listed in untestable.txt with Lean's message."""
import json, os, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__))
proj = sys.argv[1]
header = open(os.path.join(here, 'header.lean')).read()
rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(here, 'entries.tsv')) if l.strip()]
hl = header.count('\n')
src = header + ''.join(f'#eval IO.println s!"@@{i} {{repr ({e})}}"\n' for i, (_, e) in enumerate(rows))
open(os.path.join(here, 'Values.lean'), 'w').write(src)
p = subprocess.run(['lake', 'env', 'lean', '--json', os.path.join(here, 'Values.lean')], cwd=proj, capture_output=True, text=True)
vals, errs = {}, {}
for line in p.stdout.splitlines():
    m = json.loads(line)
    i = m['pos']['line'] - hl - 1
    if m['severity'] == 'error':
        errs.setdefault(i, m['data'].strip().splitlines()[0][:160])
    for d in m['data'].splitlines():
        if d.startswith('@@'):
            k, v = d[2:].split(' ', 1)
            vals[int(k)] = v
with open(os.path.join(here, 'cases.jsonl'), 'w') as f, open(os.path.join(here, 'untestable.txt'), 'w') as u:
    for i, (entry, e) in enumerate(rows):
        if i in errs or i not in vals:
            u.write(f'{entry}\t{e}\t{errs.get(i, "no value")}\n')
            continue
        v = vals[i].replace('\n', ' ')
        f.write(json.dumps(dict(name=f't{i}', prop=f'({e}) = ({v})', input=f'{i} {entry}')) + '\n')
        f.write(json.dumps(dict(name=f'f{i}', prop=f'¬(({e}) = ({v}))', input=f'{i} {entry}')) + '\n')
print(len(vals), 'values,', len(errs), 'errors')
