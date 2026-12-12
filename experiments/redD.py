#!/usr/bin/env python3
"""Reduced problem with D fixed: psi good on [1,M], psi in {0,1} on [1,D-1] using both, psi(D)=2.
Max number of line positions (positions 0..ell-1)."""
import sys
from pysat.solvers import Cadical153
from rado import triples
def build(a, b, ell, D):
    M = a*a + a + 1; L = ell - 1
    P_ = lambda u, k: 3 * (u - 1) + k + 1
    F_ = lambda j, k: 3 * M + 3 * j + k + 1
    S = Cadical153()
    for u in range(1, M + 1): S.add_clause([P_(u, 0), P_(u, 1), P_(u, 2)])
    for j in range(L + 1): S.add_clause([F_(j, 0), F_(j, 1), F_(j, 2)])
    for T in triples(a, b, M):
        for k in range(3): S.add_clause([-P_(t, k) for t in T])
    for i in range(L + 1):
        for j in range(i + 1, min(L, i + M) + 1):
            for k in range(3): S.add_clause([-F_(i, k), -F_(j, k), -P_(j - i, k)])
    for j in range(L + 1):
        t = 1 + a * j
        if t % b == 0 and t // b <= M:
            for k in range(3): S.add_clause([-F_(j, k), P_(t // b, k)])
    for u in range(1, D): S.add_clause([-P_(u, 2)])
    S.add_clause([P_(D, 2)])
    for k in (0, 1): S.add_clause([P_(u, k) for u in range(1, D)])
    return S
def maxlen(a, b, D, hi):
    lo = D + 1
    def ok(ell): S = build(a, b, ell, D); r = S.solve(); S.delete(); return r
    if not ok(lo): return None
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(mid): lo = mid
        else: hi = mid - 1
    return lo
if __name__ == '__main__':
  a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1; L1 = M + 2*b + 1
  Ds = [int(x) for x in sys.argv[3:]] or range(3, M + 1)
  row = []
  for D in Ds:
    m = maxlen(a, b, D, L1); row.append((D, m))
    print(f"D={D}: max line positions={m}  D+2b={D+2*b}  target(UNSAT)={L1}", flush=True)
