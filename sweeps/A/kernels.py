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
