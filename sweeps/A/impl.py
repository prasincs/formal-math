"""Compiled engine (inputs read at run time) as the implementation; also logs the Python model's verdict on each case
next to the compiled one (to MODEL_LOG), so ledger.py can flag model bugs."""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sops
table = {name: (args, res, f) for name, args, res, f, _ in sops.OPS}
lines = sys.stdin.read()
out = subprocess.run([sys.argv[1]], input=lines, capture_output=True, text=True, check=True).stdout
got = dict(l.split() for l in out.splitlines())
with open(os.environ["MODEL_LOG"], "a") as log:
    for l in lines.splitlines():
        name, inp = l.split("\t")
        op, *toks = inp.split(" ")
        args, res, f = table[op]
        # the expected token is the model's answer, maybe mutated; re-run the model and compare encodings
        vals = sops.decode_args(op, toks[:len(args)])
        model = sops.enc(res, sops.norm(res, f(*vals))) == toks[len(args)]
        log.write(f"{name} {op} model={str(model).lower()} compiled={got.get(name)}\n")
sys.stdout.write(out)
