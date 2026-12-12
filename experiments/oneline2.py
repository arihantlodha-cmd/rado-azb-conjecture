#!/usr/bin/env python3
"""Single line r with self-consistency: position j is element t = r + a j; if b | t then f(j) = psi(t/b).
psi on [1, Lpsi] good, Lpsi covers both the distances and the line's own owners."""
import sys
from pysat.solvers import Cadical153
from rado import triples
def maxline(a, b, D, r, cap):
    best = None
    for ell in range(D + 1, cap + 1):
        L = ell - 1; Lpsi = max(L, (r + a * (ell - 1)) // b)
        P = lambda u, k: 3 * (u - 1) + k + 1
        F = lambda j, k: 3 * Lpsi + 3 * j + k + 1
        S = Cadical153()
        for u in range(1, Lpsi + 1):
            S.add_clause([P(u, 0), P(u, 1), P(u, 2)])
            for k in range(3):
                for k2 in range(k + 1, 3): S.add_clause([-P(u, k), -P(u, k2)])
        for j in range(ell): S.add_clause([F(j, 0), F(j, 1), F(j, 2)])
        for T in triples(a, b, Lpsi):
            for k in range(3): S.add_clause([-P(t, k) for t in T])
        for u in range(1, D): S.add_clause([-P(u, 2)])
        S.add_clause([P(D, 2)])
        for k in (0, 1): S.add_clause([P(u, k) for u in range(1, D)])
        for i in range(ell):
            for j in range(i + 1, ell):
                for k in range(3): S.add_clause([-F(i, k), -F(j, k), -P(j - i, k)])
        for j in range(ell):
            t = r + a * j
            if t % b == 0:
                for k in range(3): S.add_clause([-F(j, k), P(t // b, k)]); S.add_clause([F(j, k), -P(t // b, k)])
        ok = S.solve(); S.delete()
        if not ok: return ell - 1
    return f">={cap}"
a, b = int(sys.argv[1]), int(sys.argv[2])
for D in [int(x) for x in sys.argv[3:]]:
    res = {r: maxline(a, b, D, r, D + 2 * b + 6) for r in range(1, a + 1)}
    print(f"a={a} b={b} D={D} (D+2b={D+2*b}): max length per line r: {res}", flush=True)
