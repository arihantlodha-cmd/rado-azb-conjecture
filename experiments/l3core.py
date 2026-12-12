#!/usr/bin/env python3
"""L3: psi uses all 3 colours on [1, M-1] => no good chi on [1, N-a]. Deletion-MUS over elements of [1, N-a]
(the three 'colour k occurs among b*1..b*(M-1)' clauses are kept; only selected elements count)."""
import sys, time
from pysat.solvers import Cadical153
from rado import conj, triples
v = lambda t, k: 3 * (t - 1) + k + 1
def l3core(a, b):
    M = a * a + a + 1; n = conj(a, b) - a
    sel = lambda t: 3 * n + t
    S = Cadical153()
    for t in range(1, n + 1): S.add_clause([v(t, 0), v(t, 1), v(t, 2), -sel(t)])
    for T in triples(a, b, n):
        for k in range(3): S.add_clause([-v(t, k) for t in T] + [-sel(t) for t in T])
    for k in range(3): S.add_clause([v(b * u, k) for u in range(1, M)])
    for u in range(1, M): S.add_clause([sel(b * u)])     # the multiples b u, u < M, are always present
    assum = [sel(t) for t in range(1, n + 1)]
    assert S.solve(assumptions=assum) is False
    cur = sorted(l - 3 * n for l in S.get_core())
    for t in sorted(cur, reverse=True):
        if t not in cur: continue
        trial = [x for x in cur if x != t]
        if S.solve(assumptions=[sel(x) for x in trial]) is False:
            c2 = set(l - 3 * n for l in S.get_core()); cur = [x for x in trial if x in c2]
    return n, sorted(cur)
if __name__ == "__main__":
    for ab in sys.argv[1:]:
        a, b = map(int, ab.split(",")); t0 = time.time(); n, C = l3core(a, b); M = a*a+a+1
        nonpsi = [t for t in C if not (t % b == 0 and t // b < M)]
        print(f"a={a} b={b} n=N-a={n}: |core elements outside the psi block|={len(nonpsi)} ({time.time()-t0:.0f}s)\n   {nonpsi}", flush=True)
