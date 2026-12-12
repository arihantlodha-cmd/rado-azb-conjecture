"""Independent re-check of the window light lemma (fresh encoding, totalizer cardinality, Glucose4 + MiniSat22).
Also: SAT models are verified by a direct checker.  Usage: winlight_indep.py D T m"""
import sys, time, itertools
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22
D, T, m = map(int, sys.argv[1:4])
vp = IDPool()
f = lambda j, c: vp.id(('f', j, c))
p = lambda u, c: vp.id(('p', u, c))
cnf = CNF()
for j in range(T + 1):
    cnf.append([f(j, c) for c in range(3)])
    for c, d in itertools.combinations(range(3), 2): cnf.append([-f(j, c), -f(j, d)])
for u in range(1, T + 1):
    cnf.append([p(u, c) for c in range(3)])
    for c, d in itertools.combinations(range(3), 2): cnf.append([-p(u, c), -p(u, d)])
for i in range(T + 1):
    for j in range(i + 1, T + 1):
        for c in range(3): cnf.append([-f(i, c), -f(j, c), -p(j - i, c)])
for u in range(1, D): cnf.append([-p(u, 2)])
cnf.append([p(D, 2)])
cnf.append([p(u, 0) for u in range(1, D)]); cnf.append([p(u, 1) for u in range(1, D)])
for c in (0, 1):
    enc = CardEnc.atleast([f(j, c) for j in range(m, T - m + 1)], bound=3, vpool=vp, encoding=EncType.totalizer)
    cnf.extend(enc.clauses)
def check(model):
    s = set(x for x in model if x > 0)
    F = [next(c for c in range(3) if f(j, c) in s) for j in range(T + 1)]
    P = [None] + [next(c for c in range(3) if p(u, c) in s) for u in range(1, T + 1)]
    assert all(not (F[i] == F[j] == P[j - i]) for i in range(T + 1) for j in range(i + 1, T + 1))
    assert set(P[1:D]) == {0, 1} and P[D] == 2
    assert min(sum(F[j] == c for j in range(m, T - m + 1)) for c in (0, 1)) >= 3
    return "".join(map(str, F))
res = []
for S in (Glucose4, Minisat22):
    t0 = time.time()
    with S(bootstrap_with=cnf.clauses) as s:
        r = s.solve(); res.append(r)
        extra = (" model verified: " + check(s.get_model())) if r else ""
    print(f"D={D} T={T} m={m} {S.__name__}: {'SAT' if r else 'UNSAT'} {time.time()-t0:.1f}s{extra}", flush=True)
assert res[0] == res[1]
