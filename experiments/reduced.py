#!/usr/bin/env python3
"""Reduced problem: psi on [1,M] (elements b u), line f on positions [0, L], L = M+2b (elements 1 + a j).
Ingredients: G = psi good on [1,M]; P = pair rule f(i)=f(j)=psi(j-i) forbidden (j-i <= M);
I = identification f(j) = psi((1+aj)/b) when b | 1+aj, (1+aj)/b <= M. Which subsets are UNSAT?"""
import sys, time
from itertools import combinations
from pysat.solvers import Cadical153
from rado import triples
def inst(a, b, L, use=("G", "P", "I"), Mpsi=None):
    M = a*a + a + 1; Mpsi = Mpsi or M
    P_ = lambda u, k: 3 * (u - 1) + k + 1
    F_ = lambda j, k: 3 * Mpsi + 3 * j + k + 1
    S = Cadical153()
    for u in range(1, Mpsi + 1): S.add_clause([P_(u, 0), P_(u, 1), P_(u, 2)])
    for j in range(L + 1): S.add_clause([F_(j, 0), F_(j, 1), F_(j, 2)])
    if "G" in use:
        for T in triples(a, b, Mpsi):
            for k in range(3): S.add_clause([-P_(t, k) for t in T])
    if "P" in use:
        for i in range(L + 1):
            for j in range(i + 1, min(L, i + Mpsi) + 1):
                for k in range(3): S.add_clause([-F_(i, k), -F_(j, k), -P_(j - i, k)])
    if "I" in use:
        for j in range(L + 1):
            t = 1 + a * j
            if t % b == 0 and t // b <= Mpsi:
                for k in range(3): S.add_clause([-F_(j, k), P_(t // b, k)])
    return S
def ok(S): r = S.solve(); S.delete(); return r
if __name__ == '__main__':
  for ab in sys.argv[1:]:
    a, b = map(int, ab.split(",")); M = a*a + a + 1; L = M + 2*b
    res = []
    for use in (("G","P","I"), ("P","I"), ("G","P")):
        res.append(f"{'+'.join(use)}: L={'SAT' if ok(inst(a,b,L,use)) else 'UNSAT'}, L-1={'SAT' if ok(inst(a,b,L-1,use)) else 'UNSAT'}")
    print(f"a={a} b={b}: " + " | ".join(res), flush=True)
