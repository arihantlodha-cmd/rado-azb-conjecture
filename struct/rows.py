import sys, random
from hlspan import build
from pysat.card import CardEnc, EncType
a = int(sys.argv[1]); k = a + 1
random.seed(1)
for t in map(int, sys.argv[2:]):
    n = 2*a + t + 1
    S, x, top = build(a, 10**6, n)
    enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=k, top_id=top, encoding=EncType.seqcounter)
    for cl in enc.clauses: S.add_clause(cl)
    sols = []
    for m in S.enum_models():
        pos = frozenset(i for i in range(n) if m[i] > 0)
        if pos not in sols: sols.append(pos)
        if len(sols) >= 400: break
    random.shuffle(sols)
    for pos in sols[:3]:
        rows = ["".join("#" if r*a + p in pos else ("." if r*a + p < n else " ") for p in range(a)) for r in range(3)]
        two = sum(1 for p in range(a) if sum(r*a+p in pos for r in range(3)) == 2)
        emp = sum(1 for p in range(a) if sum(r*a+p in pos for r in range(3)) == 0)
        print(f"t={t}  two-pt cols={two} empty cols={emp}"); [print("   " + r) for r in rows]
