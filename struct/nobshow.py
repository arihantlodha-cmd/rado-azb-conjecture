import sys
from hlspan import build
from pysat.card import CardEnc, EncType
a = int(sys.argv[1]); k = a + 1
for t in map(int, sys.argv[2:]):
    n = 2*a + t + 1
    S, x, top = build(a, 10**6, n)
    enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=k, top_id=top, encoding=EncType.seqcounter)
    for cl in enc.clauses: S.add_clause(cl)
    seen = 0; pats = set()
    for m in S.enum_models():
        pat = "".join("#" if m[i] > 0 else "." for i in range(n))
        if pat in pats: continue
        pats.add(pat); seen += 1
        if seen <= 6: print(f"t={t}", pat)
        if seen >= 200: break
    print(f"t={t}: {seen}{'+' if seen>=200 else ''} sets of size a+1")
