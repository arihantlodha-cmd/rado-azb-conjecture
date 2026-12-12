#!/usr/bin/env python3
"""For each D (reduced problem, line positions [0, ell-1] with ell = min(D+2b+1, M+2b+1)), is it forced that
 (A) psi(b) == psi(2b) != psi(1),  and  (B) f(i) != psi(1) for i in {0, b, 2b, D, D+b, D+2b} (those < ell)?
If (A) and (B) hold in every configuration, the pigeonhole on pairs (i, i+D), i in {0,b,2b} closes the case."""
import sys
from redD import build
def P_(u, k): return 3 * (u - 1) + k + 1
def check(a, b, D, ell):
    M = a*a + a + 1
    F_ = lambda j, k: 3 * M + 3 * j + k + 1
    res = {}
    # (A) negation: psi(b) != psi(2b)  or psi(b) == psi(1)
    S = build(a, b, ell, D)
    for k in range(3): S.add_clause([-P_(b, k), -P_(2 * b, k)])
    res["b!=2b possible"] = S.solve(); S.delete()
    S = build(a, b, ell, D)
    for k in range(3): S.add_clause([-P_(b, k), P_(1, k)])
    res["b==1 possible"] = S.solve(); S.delete()
    bad = []
    for i in (0, b, 2 * b, D, D + b, D + 2 * b):
        if i >= ell: continue
        S = build(a, b, ell, D)
        for k in range(3): S.add_clause([-P_(1, k), F_(i, k)])   # f(i) == psi(1)
        if S.solve(): bad.append(i)
        S.delete()
    res["f(i)==psi(1) possible at"] = bad
    return res
a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1
for D in [int(x) for x in sys.argv[3:]]:
    ell = D + 2 * b       # one less than the pigeonhole needs: configurations exist at this length
    print(f"D={D} ell={ell}: {check(a, b, D, ell)}", flush=True)
