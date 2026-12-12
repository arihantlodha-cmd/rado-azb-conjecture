#!/usr/bin/env python3
"""For D < M (reduced problem, line positions [0, D+2b-1], i.e. one short of the pigeonhole), which structural facts are forced?
 F1: psi(bk) = psi(b) for all k <= kmax (report the largest kmax forced)
 F2: psi(1) != psi(b)
 F3: f(j1 + b m) = psi(1)-colour for which m (owner positions carrying the colour of psi(1))"""
import sys
from redD import build
def P_(u, k): return 3 * (u - 1) + k + 1
def forced_eq(a, b, D, ell, s, t):
    S = build(a, b, ell, D)
    for k in range(3): S.add_clause([-P_(s, k), -P_(t, k)])
    r = S.solve(); S.delete(); return not r
def forced_ne(a, b, D, ell, s, t):
    S = build(a, b, ell, D)
    for k in range(3): S.add_clause([-P_(s, k), P_(t, k)])
    r = S.solve(); S.delete(); return not r
a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1
for D in [int(x) for x in sys.argv[3:]]:
    ell = D + 2 * b
    kmax = 0
    for k in range(2, a + 3):
        if b * k >= D: break
        if forced_eq(a, b, D, ell, b, b * k): kmax = k
        else: break
    f2 = forced_ne(a, b, D, ell, 1, b)
    print(f"a={a} b={b} D={D} ({D/M:.2f}M): psi(bk)=psi(b) forced for k<= {kmax} (a={a}); psi(1)!=psi(b) forced: {f2}", flush=True)
