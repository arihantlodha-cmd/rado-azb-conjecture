#!/bin/sh
cd "$HOME/open-problem-hunt/rado"
python3 - <<'PY' > pairs.txt
from math import gcd
for a in range(17, 41):
    for b in range(2, a):
        if gcd(a, b) == 1 and b*b + a*b < a*a + a + b: print(f"{a},{b}")
PY
for p in $(cat pairs.txt); do nice -n 15 python3 fullcheck.py $p >> fullcheck_sweep.log 2>&1; done
