#!/bin/bash
# kchk.sh DIR LOG: lake build + lake check --paranoid (six kernels), timed.
export PATH=$HOME/.elan/bin:$PATH
cd "$1" && t0=$(date +%s) && lake build > /dev/null 2>&1 && lake check --paranoid > "$2" 2>&1; echo "exit $? after $(( $(date +%s) - t0 )) s" >> "$2"
