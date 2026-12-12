#!/bin/sh
# Independent re-check of the 44 window instances (fresh encoding, Glucose4 + MiniSat22), 30 min cap per solver run.
cd "$HOME/open-problem-hunt/rado/struct" || exit 1
for D in $(seq 3 46); do
  if [ $D -eq 3 ]; then T=44; m=4; elif [ $D -le 13 ]; then T=44; m=2; else T=$((3*D+4)); m=2; fi
  python3 - "$D" "$T" "$m" <<'PY' >> indep_sweep.log 2>&1
import subprocess, sys
D, T, m = sys.argv[1:4]
try:
    r = subprocess.run(["nice", "-n", "15", "python3", "winlight_indep.py", D, T, m], capture_output=True, text=True, timeout=3600)
    print(r.stdout.strip() or r.stderr.strip()[-300:], flush=True)
except subprocess.TimeoutExpired:
    print(f"D={D} T={T} m={m}: TIMEOUT (60 min for both solvers)", flush=True)
PY
done
echo "indep sweep finished" >> indep_sweep.log
