import sys
from hlspan import build
from pysat.card import CardEnc, EncType
a, b, t, k = map(int, sys.argv[1:5]); n = 2*a + t + 1
S, x, top = build(a, b, n)
enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=k, top_id=top, encoding=EncType.seqcounter)
for cl in enc.clauses: S.add_clause(cl)
cnt = 0
for m in S.enum_models():
    pos = [i for i in range(n) if m[i] > 0]
    print("".join("#" if i in pos else "." for i in range(n)), pos)
    dl = sorted({q - p for p in pos for q in pos if q > p})
    print("   diffs>2a:", [d for d in dl if d > 2*a], " small diffs absent:", [u for u in range(1, a) if u not in dl])
    cnt += 1
    if cnt >= 3: break
