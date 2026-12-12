"""g(D): max number of non-c2 positions in a window of D consecutive line positions, given psi good 2-coloured on [1,D-1]
(both colours used). Chain criterion closes D if 2*g(D) < D."""
import sys
from math import gcd
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from rado import triples
def g(a, b, D):
    pool = IDPool(); P = lambda u, k: pool.id(("p", u, k)); F = lambda j, k: pool.id(("f", j, k))
    cl = []
    for u in range(1, D):
        cl.append([P(u, 0), P(u, 1)]); cl.append([-P(u, 0), -P(u, 1)])
    for T in triples(a, b, D - 1):
        for k in range(2): cl.append([-P(t, k) for t in T])
    for k in range(2): cl.append([P(u, k) for u in range(1, D)])
    for i in range(D):
        cl.append([-F(i, 0), -F(i, 1)])
        for j in range(i + 1, D):
            for k in range(2): cl.append([-F(i, k), -F(j, k), -P(j - i, k)])
    lits = [F(i, k) for i in range(D) for k in range(2)]
    lo, hi = 0, D
    while lo < hi:
        mid = (lo + hi + 1) // 2
        card = CardEnc.atleast(lits, bound=mid, vpool=pool, encoding=EncType.seqcounter)
        S = Cadical153(bootstrap_with=cl + card.clauses); r = S.solve(); S.delete()
        if r: lo = mid
        else: hi = mid - 1
    return lo
a, b = int(sys.argv[1]), int(sys.argv[2])
for D in [int(x) for x in sys.argv[3:]]:
    v = g(a, b, D); print(f"a={a} b={b} D={D} ({D/a:.1f}a): g={v}  2g/D={2*v/D:.2f}  {'CLOSES' if 2*v < D else 'open'}", flush=True)
