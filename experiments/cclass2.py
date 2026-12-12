#!/usr/bin/env python3
"""All good 2-colourings of [1,K]; summarise the class C of b: multiples part, extras (non-multiples or multiples beyond),
and which elements are ever in C."""
import sys
from collections import Counter
from lift import base, v
def allC(a, b, K, lim=100000):
    S = base(a, b, K, 2); S.add_clause([v(b, 0)]); out = []
    while len(out) < lim and S.solve():
        mod = S.get_model()
        C = frozenset(t for t in range(1, K + 1) if mod[v(t, 0) - 1] > 0); out.append(C)
        S.add_clause([-v(t, k) for t in range(1, K + 1) for k in range(2) if mod[v(t, k) - 1] > 0])
    S.delete(); return out
if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2])
    for K in [int(x) for x in sys.argv[3:]]:
        Cs = allC(a, b, K)
        core = frozenset.intersection(*Cs); ever = frozenset.union(*Cs)
        def lp(t): r = t % a or a; return (r, (t - r) // a)
        print(f"a={a} b={b} K={K} (floor(K/a)={K//a}): #colourings={len(Cs)}  always-C={sorted(core)}\n   sometimes-C={[(t, lp(t)) for t in sorted(ever - core)]}", flush=True)
