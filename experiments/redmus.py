#!/usr/bin/env python3
"""Deletion-MUS of the reduced problem over its elements (psi(u), u in [1,M]; f(j), j in [0, M+2b])."""
import sys, time
from pysat.solvers import Cadical153
from rado import triples
def redmus(a, b):
    M = a*a + a + 1; L = M + 2*b
    P_ = lambda u, k: 3 * (u - 1) + k + 1
    F_ = lambda j, k: 3 * M + 3 * j + k + 1
    base = 3 * (M + L + 1)
    sp = lambda u: base + u            # selector for psi(u)
    sf = lambda j: base + M + 1 + j    # selector for f(j)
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
    allsel = [sp(u) for u in range(1, M + 1)] + [sf(j) for j in range(L + 1)]
    assert S.solve(assumptions=allsel) is False
    cur = [l for l in allsel if l in set(S.get_core())]
    for l in sorted(cur, reverse=True):
        if l not in cur: continue
        trial = [x for x in cur if x != l]
        if S.solve(assumptions=trial) is False:
            c2 = set(S.get_core()); cur = [x for x in trial if x in c2]
    us = sorted(l - base for l in cur if l <= base + M); js = sorted(l - base - M - 1 for l in cur if l > base + M)
    return us, js
for ab in sys.argv[1:]:
    a, b = map(int, ab.split(",")); t0 = time.time(); us, js = redmus(a, b)
    print(f"a={a} b={b} M={a*a+a+1}: |psi part|={len(us)} |line part|={len(js)} total={len(us)+len(js)} ({time.time()-t0:.0f}s)\n   psi u: {us}\n   line j: {js}", flush=True)
