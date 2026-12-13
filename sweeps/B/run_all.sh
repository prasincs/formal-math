#!/bin/bash
# Part 2 runs. N cases per seed; seeds 1-4. Runtime engine with kernel on every case, then literal engine.
set -u
export PATH=$HOME/.elan/bin:$PATH
N=${N:-2100}
SEEDS=${SEEDS:-$(seq 1 12)}
cd "$(dirname "$0")"
rm -f runs/model.log
for s in $SEEDS; do
  t0=$(date +%s); python3 lean_diff.py engine --generate "python3 ops.py" --examples $N --seed $s --kernel-sample 100000 --json runs/rt-s$s.json -- python3 impl_rt.py engine runs/model.log | tail -2
  echo "rt seed $s wall $(( $(date +%s) - t0 )) s"
done
for s in $SEEDS; do
  t0=$(date +%s); python3 lean_diff.py engine --generate "python3 ops.py" --examples $N --seed $s --kernel-sample 0 --json runs/lit-s$s.json -- python3 impl_lit.py litproj | tail -2
  echo "lit seed $s wall $(( $(date +%s) - t0 )) s"
done
