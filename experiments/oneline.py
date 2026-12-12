#!/usr/bin/env python3
"""Single-line test. psi: [1,L] -> 3 colours, good for a x + b y = b z on [1,L], psi(u) in {0,1} for u < D with both
used, psi(D) = 2. One line f on positions [0, ell-1] with no f(i) = f(j) = psi(j-i). Max ell?"""
import sys
from pysat.solvers import Cadical153
from rado import triples
def maxline(a, b, D, cap):
    for ell in range(D + 1, cap + 1):
        L = ell - 1
        P = lambda u, k: 3 * (u - 1) + k + 1
        F = lambda j, k: 3 * L + 3 * j + k + 1
        S = Cadical153()
        for u in range(1, L + 1): S.add_clause([P(u, 0), P(u, 1), P(u, 2)])
        for j in range(ell): S.add_clause([F(j, 0), F(j, 1), F(j, 2)])
        for T in triples(a, b, L):
            for k in range(3): S.add_clause([-P(t, k) for t in T])
        for u in range(1, D): S.add_clause([-P(u, 2)])
        S.add_clause([P(D, 2)])
        for k in (0, 1): S.add_clause([P(u, k) for u in range(1, D)])
        for i in range(ell):
            for j in range(i + 1, ell):
                for k in range(3): S.add_clause([-F(i, k), -F(j, k), -P(j - i, k)])
        ok = S.solve(); S.delete()
        if not ok: return ell - 1
    return f">={cap}"
a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1
for D in [int(x) for x in sys.argv[3:]]:
    print(f"a={a} b={b} D={D}: max single line length = {maxline(a, b, D, D + 2*b + 12)}  (D+2b = {D + 2*b})", flush=True)
