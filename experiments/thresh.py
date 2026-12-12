#!/usr/bin/env python3
"""Smallest n such that NO good 3-colouring of [1, n] satisfies a given pattern (monotone in n)."""
import sys
from pysat.solvers import Cadical153
from rado import conj, triples, in_range
v = lambda t, k: 3 * (t - 1) + k + 1
def exists(a, b, n, eqs=(), neqs=()):
    S = Cadical153()
    for t in range(1, n + 1):
        S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
        for k in range(3):
            for k2 in range(k + 1, 3): S.add_clause([-v(t, k), -v(t, k2)])
    for T in triples(a, b, n):
        for k in range(3): S.add_clause([-v(t, k) for t in T])
    for (s, t) in eqs:
        for k in range(3): S.add_clause([-v(s, k), v(t, k)])
    for (s, t) in neqs:
        for k in range(3): S.add_clause([-v(s, k), -v(t, k)])
    r = S.solve(); S.delete(); return r
def threshold(a, b, eqs=(), neqs=(), hi=None):
    hi = hi or conj(a, b); lo = max(max((max(p) for p in list(eqs) + list(neqs)), default=1), 1)
    if exists(a, b, hi, eqs, neqs): return None
    while lo < hi:
        mid = (lo + hi) // 2
        if exists(a, b, mid, eqs, neqs): lo = mid + 1
        else: hi = mid
    return lo
if __name__ == "__main__":
    for b in (3, 4, 5):
        for a in range(b + 1, b + 10):
            if not in_range(a, b): continue
            t1 = threshold(a, b, eqs=[(1, b)])          # chi(1) = chi(b) impossible from n = t1
            t2 = threshold(a, b, eqs=[(1, b * b)], hi=conj(a, b)) # is chi(1) = chi(b^2) forced? (here: impossible to be equal?)
            t3 = threshold(a, b, neqs=[(1, b * b)])     # chi(1) != chi(b^2) impossible from n = t3
            print(f"a={a} b={b} N={conj(a,b)}: c(1)=c(b) dies at {t1}; c(1)!=c(b^2) dies at {t3}; c(1)=c(b^2) dies at {t2}", flush=True)
