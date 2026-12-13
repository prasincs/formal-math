#!/bin/bash
# sweepx.sh SEED: the fast-engine-only table (kernel cannot reduce these): runtime engine + model, then literal engine.
set -u
export PATH=$HOME/.elan/bin:$PATH LEAN_BACKTRACE=0 SOPS_TABLE=x
cd "$(dirname "$0")"
s=$1
mkdir -p runs lits/x$s
[ -f lits/x$s/lakefile.toml ] || { cp lit/lean-toolchain lits/x$s/; printf 'name = "litx%s"\n[[lean_exe]]\nname = "engine"\nroot = "Main"\n' $s > lits/x$s/lakefile.toml; }
MODEL_LOG=$PWD/runs/model.x$s.log python3 /home/user/formal-math/tools/lean_diff.py rt --generate "python3 sops.py gen" \
  --examples 2000 --seed $s --kernel-sample 0 --header Header.lean --json runs/x.rt.$s.json \
  -- python3 impl.py rtx/.lake/build/bin/engine > runs/x.rt.$s.out 2>&1; echo "xrt $s exit $?" >> runs/status
python3 /home/user/formal-math/tools/lean_diff.py rt --generate "python3 sops.py gen" \
  --examples 2000 --seed $s --kernel-sample 0 --header Header.lean --json runs/x.lit.$s.json \
  -- python3 impl_lit.py lits/x$s > runs/x.lit.$s.out 2>&1; echo "xlit $s exit $?" >> runs/status
