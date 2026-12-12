#!/usr/bin/env python3
"""AZB Conjecture 1.2: R3(a x + a y = b z) = a^3 b for odd a, gcd(a,b)=1, 3 <= a < b <= 2a-1.
Solutions: z = a w, x + y = b w. Triples {x, b w - x, a w}."""
import sys, time
from math import gcd
from pysat.solvers import Cadical153
def in_range(a, b): return a % 2 == 1 and gcd(a, b) == 1 and 3 <= a < b <= 2 * a - 1
def conj(a, b): return a**3 * b
def triples(a, b, N):
    for w in range(1, N // a + 1):
        z = a * w
        for x in range(max(1, b * w - N), b * w // 2 + 1):
            yield tuple(sorted({x, b * w - x, z}))
def solve(a, b, N, budget=None):
    v = lambda t, k: 3 * (t - 1) + k + 1
    S = Cadical153()
    for t in range(1, N + 1): S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    for T in triples(a, b, N):
        for k in range(3): S.add_clause([-v(t, k) for t in T])
    S.add_clause([v(1, 0)])
    r = S.solve(); S.delete(); return r
def critical(a, b, N):
    v = lambda t, k: 3 * (t - 1) + k + 1
    sel = lambda t: 3 * N + t
    S = Cadical153()
    for t in range(1, N + 1): S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    for T in triples(a, b, N):
        for k in range(3): S.add_clause([-v(t, k) for t in T] + [-sel(t) for t in T])
    assert S.solve(assumptions=[sel(t) for t in range(1, N + 1)]) is False
    cur = sorted(l - 3 * N for l in S.get_core())
    for t in sorted(cur, reverse=True):
        if t not in cur: continue
        trial = [x for x in cur if x != t]
        if S.solve(assumptions=[sel(x) for x in trial]) is False:
            c2 = set(l - 3 * N for l in S.get_core()); cur = [x for x in trial if x in c2]
    S.delete(); return sorted(cur)
if __name__ == "__main__":
    mode = sys.argv[1]
    for ab in sys.argv[2:]:
        a, b = map(int, ab.split(",")); N = conj(a, b); t0 = time.time()
        if mode == "check":
            print(f"a={a} b={b} N={N}: N-1 {'SAT' if solve(a,b,N-1) else 'UNSAT'}, N {'SAT' if solve(a,b,N) else 'UNSAT'} ({time.time()-t0:.0f}s)", flush=True)
        else:
            C = critical(a, b, N); print(f"a={a} b={b} N={N} |MUS|={len(C)} ({time.time()-t0:.0f}s) {C if len(C) < 60 else ''}", flush=True)
