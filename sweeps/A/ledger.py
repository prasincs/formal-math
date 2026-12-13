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
