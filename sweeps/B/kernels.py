"""Cross-kernel check: rebuild the Part 2 cases from the seeds, state each as `decide P = b := by decide +kernel` with b
the model's answer (which every engine agreed on), add the Part 1 cases the kernel accepted, and write a Lake project for
`lake check --paranoid` (six kernels).  kernels.py OUT_DIR N SEED [SEED...]"""
import io, json, os, sys, contextlib
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import ops
out, n, seeds = sys.argv[1], int(sys.argv[2]), [int(s) for s in sys.argv[3:]]
seen, thms = set(), []
for seed in seeds:
    reqs = ''.join(json.dumps(dict(id=k, seed=seed * 1_000_003 + k, choices=[])) + '\n' for k in range(n))
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        sys.stdin = io.StringIO(reqs)
        ops.gen()
    for line in buf.getvalue().splitlines():
        c = json.loads(line)
        if c['prop'] in seen:
            continue
        seen.add(c['prop'])
        thms.append(f'theorem k{len(thms)} : decide ({c["prop"]}) = {str(ops.truth(c["input"])).lower()} := by decide +kernel')
os.makedirs(os.path.join(out, 'Sweep'), exist_ok=True)
mods = [thms[i:i + 2000] for i in range(0, len(thms), 2000)]
for i, m in enumerate(mods):
    open(os.path.join(out, 'Sweep', f'M{i}.lean'), 'w').write('\n'.join(m) + '\n')
# Part 1: the cases the kernel accepted in runs/p1.json, with the answer every engine gave
p1 = json.load(open(os.path.join(here, 'runs/p1.json')))
ok = {s['name']: s['value'] for s in p1['sampled'] if s['kernel'] == 'accepted'}
cases = [json.loads(l) for l in open(os.path.join(here, 'p1/cases.jsonl'))]
p1thms = [f'theorem p1_{c["name"]} : decide ({c["prop"]}) = {str(ok[c["name"]]).lower()} := by decide +kernel'
          for c in cases if c['name'] in ok]
hdr = open(os.path.join(here, 'p1/header.lean')).read().replace('@[noinline] def bb', '@[noinline] def bb')
open(os.path.join(out, 'Sweep', 'P1.lean'), 'w').write(hdr + '\n'.join(p1thms) + '\n')
open(os.path.join(out, 'Sweep.lean'), 'w').write(''.join(f'import Sweep.M{i}\n' for i in range(len(mods))) + 'import Sweep.P1\n')
open(os.path.join(out, 'lakefile.toml'), 'w').write('name = "sweep"\ndefaultTargets = ["Sweep"]\n[[lean_lib]]\nname = "Sweep"\n')
open(os.path.join(out, 'lean-toolchain'), 'w').write('leanprover/lean4:v4.36.0\n')
print(len(thms), 'Part 2 theorems in', len(mods), 'modules;', len(p1thms), 'Part 1 theorems')
