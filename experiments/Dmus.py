#!/usr/bin/env python3
"""MUS size of the reduced problem with D fixed (psi 2-coloured on [1,D-1], psi(D) new), line positions [0, D+2b]."""
import sys, time
from pysat.solvers import Cadical153
from rado import triples
def dmus(a, b, D, L=None):
    M = a*a + a + 1
    if L is None: L = D + 2*b
    P_ = lambda u, k: 3 * (u - 1) + k + 1
    F_ = lambda j, k: 3 * M + 3 * j + k + 1
    base = 3 * (M + L + 1)
    sp = lambda u: base + u; sf = lambda j: base + M + 1 + j
    S = Cadical153()
    for u in range(1, M + 1): S.add_clause([P_(u, 0), P_(u, 1), P_(u, 2)])
    for j in range(L + 1): S.add_clause([F_(j, 0), F_(j, 1), F_(j, 2)])
    for T in triples(a, b, M):
        for k in range(3): S.add_clause([-P_(t, k) for t in T] + [-sp(t) for t in T])
    for i in range(L + 1):
        for j in range(i + 1, min(L, i + M) + 1):
            for k in range(3): S.add_clause([-F_(i, k), -F_(j, k), -P_(j - i, k), -sf(i), -sf(j), -sp(j - i)])
    for j in range(L + 1):
        t = 1 + a * j
        if t % b == 0 and t // b <= M:
            for k in range(3): S.add_clause([-F_(j, k), P_(t // b, k), -sf(j), -sp(t // b)])
    # D structure (hard constraints, not selectable): colour 2 absent on [1,D-1], psi(D)=2, both 0 and 1 used before D
    for u in range(1, D): S.add_clause([-P_(u, 2)])
    S.add_clause([P_(D, 2)])
    for k in (0, 1): S.add_clause([P_(u, k) for u in range(1, D)])
    allsel = [sp(u) for u in range(1, M + 1)] + [sf(j) for j in range(L + 1)]
    if S.solve(assumptions=allsel): return None
    cur = [l for l in allsel if l in set(S.get_core())]
    for l in sorted(cur, reverse=True):
        if l not in cur: continue
        trial = [x for x in cur if x != l]
        if S.solve(assumptions=trial) is False:
            c2 = set(S.get_core()); cur = [x for x in trial if x in c2]
    us = sorted(l - base for l in cur if l <= base + M); js = sorted(l - base - M - 1 for l in cur if l > base + M)
    return us, js
for spec in sys.argv[1:]:
    parts = spec.split(","); a, b, frac = int(parts[0]), int(parts[1]), parts[2]; M = a*a + a + 1
    D = M - 1 if frac == "m1" else (int(frac) if frac.isdigit() else int(float(frac) * M))
    Lx = int(parts[3]) if len(parts) > 3 else None
    t0 = time.time(); r = dmus(a, b, D, Lx)
    if r is None: print(f"a={a} b={b} D={D}: SAT (no contradiction at D+2b+1)", flush=True); continue
    us, js = r
    print(f"a={a} b={b} M={M} D={D}: |psi|={len(us)} |line|={len(js)} total={len(us)+len(js)} ({time.time()-t0:.0f}s)\n   psi u: {us}\n   line j: {js}", flush=True)
