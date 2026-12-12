"""Test the local-lemma conjecture T+1 <= D+2a+C: the local instance with T = D+2a+C must be UNSAT,
for every admissible pair (a,b) and every 3 <= D < 4.5a."""
import sys, time
from math import gcd
from localD import sat
C = int(sys.argv[3]) if len(sys.argv) > 3 else 8
viol = 0; n = 0; t0 = time.time()
for a in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    for b in range(2, a):
        if gcd(a, b) != 1 or b*b + a*b >= a*a + a + b: continue
        for D in range(3, int(4.5*a)):
            T = D + 2*a + max(8, b + 2); n += 1
            if sat(a, b, D, T): viol += 1; print(f"VIOLATION a={a} b={b} D={D}: {T+1} positions feasible", flush=True)
    print(f"a={a} done ({n} cases, {viol} violations, {time.time()-t0:.0f}s)", flush=True)
