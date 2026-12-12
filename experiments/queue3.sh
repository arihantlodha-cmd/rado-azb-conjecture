#!/bin/sh
# Sequential queue: wait for certify 31..40, compress, Lean-certify a=41..50 (compressing after each a), then SAT-only a=51..55.
cd "$HOME/open-problem-hunt/radolean"
while pgrep -f "certify.py 31 40" >/dev/null; do sleep 60; done
./compress_certs.sh
for a in 41 42 43 44 45 46 47 48 49 50; do
  avail=$(df -g "$HOME" | tail -1 | awk '{print $4}')
  if [ "$avail" -lt 6 ]; then echo "stopping at a=$a: only ${avail}G free" >> certify.log; break; fi
  python3 certify.py $a $a
  ./compress_certs.sh
done
cd "$HOME/open-problem-hunt/rado"
python3 - <<'PY' > pairs3.txt
from math import gcd
for a in range(51, 56):
    for b in range(2, a):
        if gcd(a, b) == 1 and b*b + a*b < a*a + a + b: print(f"{a},{b}")
PY
for p in $(cat pairs3.txt); do nice -n 15 python3 fullcheck.py $p >> fullcheck_sweep2.log 2>&1; done
