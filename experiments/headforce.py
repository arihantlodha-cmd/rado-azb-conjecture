#!/usr/bin/env python3
"""In the reduced problem (psi on [1,M] good, line positions [0, ell-1]), for which ell is the head structure forced:
  psi(u) == psi(1) for b !| u <= ab, psi(u) == psi(b) for b | u <= ab, psi(1) != psi(b)?"""
import sys
from reduced import inst
def P_(u, k): return 3 * (u - 1) + k + 1
def forced(a, b, ell):
    M = a*a + a + 1; ab = a * b
    facts = [("ne", 1, b)] + [("eq", 1, u) for u in range(2, ab + 1) if u % b] + [("eq", b, u) for u in range(2 * b, ab + 1, b)]
    bad = []
    for kind, s, t in facts:
        S = inst(a, b, ell - 1)
        # assert the negation of the fact; if SAT the fact is not forced
        if kind == "eq":   # negation: psi(s) != psi(t)
            for k in range(3): S.add_clause([-P_(s, k), -P_(t, k)])
        else:              # negation: psi(s) == psi(t)
            for k in range(3): S.add_clause([-P_(s, k), P_(t, k)])
        if S.solve(): bad.append((kind, s, t))
        S.delete()
    return bad
a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1
for ell in [int(x) for x in sys.argv[3:]]:
    bad = forced(a, b, ell)
    print(f"a={a} b={b} line length {ell} (M+2b+1={M+2*b+1}): {'ALL head facts forced' if not bad else f'{len(bad)} not forced, e.g. {bad[:6]}'}", flush=True)
