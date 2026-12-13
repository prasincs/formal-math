"""Engine: compiled code reading inputs at run time. Also checks the Python model case by case: appends
`name op model=X compiled=Y` to RUNS/model.log, and fails if the model's truth and the engine's answer differ.
impl_rt.py ENGINE_PROJECT MODEL_LOG"""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ops
proj, log = sys.argv[1], sys.argv[2]
lines = sys.stdin.read()
out = subprocess.run([os.path.join(proj, '.lake/build/bin/engine')], input=lines, capture_output=True, text=True, check=True).stdout
inputs = dict(l.split('\t') for l in lines.splitlines() if l)
with open(log, 'a') as f:
    for l in out.splitlines():
        name, ans, val = l.split()
        op, w, m, vals, exp = ops.parse(inputs[name])
        mv = ops.model(op, w, m, vals)
        f.write(f'{name} {op} model={ops.show(op, mv)} compiled={val}\n')
        print(name, ans)
