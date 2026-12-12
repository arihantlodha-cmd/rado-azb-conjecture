#!/usr/bin/env python3
"""L2: psi = canonical extremal 2-colouring on [1, M-1] (fixed as facts) => no good chi on [1, N].
Deletion-MUS over (a) the non-fixed elements and (b) the fixed facts. Does it stay bounded as a grows?"""
import sys, time
from pysat.solvers import Cadical153
from rado import conj, triples
from lift import canon_psi
v = lambda t, k: 3 * (t - 1) + k + 1
def l2core(a, b):
    N = conj(a, b); M = a * a + a + 1
    sel = lambda t: 3 * N + t
    S = Cadical153()
    for t in range(1, N + 1): S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    for T in triples(a, b, N):
        for k in range(3): S.add_clause([-v(t, k) for t in T] + [-sel(t) for t in T])
    fixed = {b * u: canon_psi(a, b, u) for u in range(1, M)}
    fsel = lambda t: 4 * N + t
    for t, c in fixed.items(): S.add_clause([-fsel(t), v(t, c)])
    assum = [sel(t) for t in range(1, N + 1)] + [fsel(t) for t in fixed]
    assert S.solve(assumptions=assum) is False
    core = set(S.get_core())
    cur = [l for l in assum if l in core]
    for l in sorted(cur, key=lambda l: (l > 4 * N, -(l % N))):
        if l not in cur: continue
        trial = [x for x in cur if x != l]
        if S.solve(assumptions=trial) is False:
            c2 = set(S.get_core()); cur = [x for x in trial if x in c2]
    els = sorted(l - 3 * N for l in cur if l <= 4 * N)
    facts = sorted(l - 4 * N for l in cur if l > 4 * N)
    return N, els, facts
if __name__ == "__main__":
    for ab in sys.argv[1:]:
        a, b = map(int, ab.split(",")); t0 = time.time()
        N, els, facts = l2core(a, b)
        print(f"a={a} b={b} N={N}: |elements|={len(els)} |psi facts used|={len(facts)} ({time.time()-t0:.0f}s)", flush=True)
        print(f"   elements: {els}\n   facts (t=b u): {[t // b for t in facts]}", flush=True)
