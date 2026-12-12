#!/usr/bin/env python3
"""Minimal critical sets: smallest-ish S subset of [1,N] such that every 3-colouring of S has a monochromatic
solution of a x + b y = b z inside S. Deletion-based MUS over element selectors (no colour symmetry breaking)."""
import sys, json
from pysat.solvers import Cadical153
from rado import conj, triples

def critical(a, b, N, order=None):
    v = lambda t, k: 3 * (t - 1) + k + 1
    sel = lambda t: 3 * N + t
    S = Cadical153()
    for t in range(1, N + 1): S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    for T in triples(a, b, N):
        for k in range(3): S.add_clause([-v(t, k) for t in T] + [-sel(t) for t in T])
    cur = list(range(1, N + 1))
    assert S.solve(assumptions=[sel(t) for t in cur]) is False
    core = sorted(-0 + l - 3 * N for l in S.get_core())
    cur = core
    for t in (order or sorted(cur, reverse=True)):
        if t not in cur: continue
        trial = [x for x in cur if x != t]
        if S.solve(assumptions=[sel(x) for x in trial]) is False:
            c2 = set(l - 3 * N for l in S.get_core())
            cur = [x for x in trial if x in c2]
    S.delete()
    return sorted(cur)

if __name__ == "__main__":
    a, b = int(sys.argv[1]), int(sys.argv[2])
    N = conj(a, b)
    C = critical(a, b, N)
    print(f"a={a} b={b} N={N} |C|={len(C)}")
    print(C)
    json.dump({"a": a, "b": b, "N": N, "C": C}, open(f"core_a{a}_b{b}.json", "w"))
