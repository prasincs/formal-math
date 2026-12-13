#!/bin/bash
# sweep.sh SEED: one 2000-case run through the runtime engine (kernel judges every case) and the literal engine.
set -u
export PATH=$HOME/.elan/bin:$PATH LEAN_BACKTRACE=0
cd "$(dirname "$0")"
s=$1
mkdir -p runs lits/$s
[ -f lits/$s/lakefile.toml ] || { cp lit/lean-toolchain lits/$s/; printf 'name = "lit%s"\n[[lean_exe]]\nname = "engine"\nroot = "Main"\n' $s > lits/$s/lakefile.toml; }
MODEL_LOG=$PWD/runs/model.$s.log python3 /home/user/formal-math/tools/lean_diff.py rt --generate "python3 sops.py gen" \
  --examples 2000 --seed $s --kernel-sample 100000 --header Header.lean --json runs/rt.$s.json \
  -- python3 impl.py rt/.lake/build/bin/engine > runs/rt.$s.out 2>&1; echo "rt $s exit $?" >> runs/status
python3 /home/user/formal-math/tools/lean_diff.py rt --generate "python3 sops.py gen" \
  --examples 2000 --seed $s --kernel-sample 0 --header Header.lean --json runs/lit.$s.json \
  -- python3 impl_lit.py lits/$s > runs/lit.$s.out 2>&1; echo "lit $s exit $?" >> runs/status
