"""Findings ledger. ledger.py RUNS_DIR > FINDINGS.md  (RUNS_DIR: lean_diff --json reports, model.log, kernels*.log)
As in the scalar sweep, plus: a kernel 'failed to reduce' verdict is listed as untestable, not as kernel-vs-all."""
import glob, json, os, re, sys
d = sys.argv[1]
rows, findings, untestable = [], [], []
for path in sorted(glob.glob(os.path.join(d, '*.json'))):
    r = json.load(open(path))
    run = os.path.basename(path)[:-5]
    rows.append((run, r['cases'], r['false'], len(r['disagreements']), len(r['sampled']),
                 sum(s['kernel'] != 'accepted' for s in r['sampled'])))
    for x in r['disagreements']:
        findings.append((run, x['name'], 'compiled-or-interpreter', f"impl {x['impl']}, eval {x['eval']}, kernel {x['kernel']} ({x['right']} right)",
                         x.get('shrunk', {}).get('prop', '')))
    for s in r['sampled']:
        if 'failed to reduce' in s['kernel']:
            untestable.append((run, s['name']))
        elif s['kernel'] != 'accepted':
            findings.append((run, s['name'], 'kernel-vs-all', f"both said {s['value']}, kernel {s['kernel']}", ''))
model = os.path.join(d, 'model.log')
if os.path.exists(model):
    n = 0
    for line in open(model):
        n += 1
        name, op, m, c = line.split()
        if m.split('=')[1] != c.split('=')[1]:
            findings.append(('model.log', name, 'model', f'{op}: {m} {c}', ''))
    rows.append(('model.log', n, '-', '-', '-', '-'))
for path in sorted(glob.glob(os.path.join(d, 'kernels*.log'))):
    text = open(path).read()
    for checker, verdict in re.findall(r'^(.*?) kernel (accepts|rejected) the solution', text, re.M):
        if verdict != 'accepts':
            why = re.findall(r'^%s: (?:invalid|rejected): (.*)$' % re.escape(checker), text, re.M)
            findings.append((os.path.basename(path), '-', 'cross-kernel', f'{checker} rejects' + (f': {why[0]}' if why else ''), ''))
    acc = re.findall(r'^(.*?) kernel accepts the solution', text, re.M)
    rows.append((os.path.basename(path), '-', '-', '-', '-', f"{len(acc)} kernels accept: {', '.join(acc)}"))
print('# Evaluator-vs-kernel sweep B (replaced implementations; BitVec): findings\n')
print('| Run | Cases | False | Disagreements | Kernel-judged | Kernel rejections |')
print('|---|---|---|---|---|---|')
for r in rows:
    print('| ' + ' | '.join(map(str, r)) + ' |')
print(f'\n## Findings ({len(findings)})\n')
print('None.' if not findings else '\n'.join(f'- **{f[2]}** {f[0]} `{f[1]}`: {f[3]}' + (f'; smallest: `{f[4]}`' if f[4] else '') for f in findings))
if untestable:
    print(f'\n## Kernel could not reduce ({len(untestable)} cases; untestable, not findings)\n')
    print(', '.join(f'{r}:`{n}`' for r, n in untestable))
