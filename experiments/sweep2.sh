#!/bin/sh
# SAT sweep a=41..55 after the Lean certification queue finishes (sequential: one heavy job at a time)
cd "$HOME/open-problem-hunt/rado"
while pgrep -f "certify.py" >/dev/null; do sleep 60; done
python3 - <<'PY' > pairs2.txt
from math import gcd
for a in range(41, 56):
    for b in range(2, a):
        if gcd(a, b) == 1 and b*b + a*b < a*a + a + b: print(f"{a},{b}")
PY
for p in $(cat pairs2.txt); do nice -n 15 python3 fullcheck.py $p >> fullcheck_sweep2.log 2>&1; done
