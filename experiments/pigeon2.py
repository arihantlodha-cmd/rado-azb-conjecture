#!/usr/bin/env python3
"""Pigeonhole at distance D with roles c0 = psi(b), c2 = psi(D) (=2 by construction), c1 = the other colour.
 (A') psi(b) == psi(2b) forced?   (B') f(p) != c1 forced at p in {0,b,2b,D,D+b,D+2b}?  (line positions [0, D+2b-1])."""
import sys
from redD import build
def P_(u, k): return 3 * (u - 1) + k + 1
a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1
F_ = lambda j, k: 3 * M + 3 * j + k + 1
for D in [int(x) for x in sys.argv[3:]]:
    ell = D + 2 * b
    S = build(a, b, ell, D)
    for k in range(3): S.add_clause([-P_(b, k), -P_(2 * b, k)])
    A = not S.solve(); S.delete()
    bad = []
    for p in (0, b, 2 * b, D, D + b):
        S = build(a, b, ell, D)
        # c1 = colour in {0,1} different from psi(b): f(p)=c1 <=> f(p)!=2 and f(p)!=psi(b)
        S.add_clause([-F_(p, 2)])
        for k in (0, 1): S.add_clause([-P_(b, k), -F_(p, k)])
        if S.solve(): bad.append(p)
        S.delete()
    print(f"a={a} b={b} D={D} ({D/M:.2f}M): psi(b)=psi(2b) forced={A}; f=c1 possible at {bad}", flush=True)
