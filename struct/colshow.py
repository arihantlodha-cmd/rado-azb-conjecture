import sys, random
from hlspan import build
from pysat.card import CardEnc, EncType
a = int(sys.argv[1]); want = int(sys.argv[2]); random.seed(3)
for t in map(int, sys.argv[3:]):
    n = 2*a + t + 1; seen = set(); shown = 0
    for s in range(400):
        S, x, top = build(a, 10**6, n)
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=a + 1, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        ass = [x(i) if random.random() < 0.5 else -x(i) for i in random.sample(range(1, n-1), 3)]
        if not S.solve(assumptions=ass): continue
        pos = frozenset(i for i in range(n) if S.get_model()[i] > 0)
        if pos in seen: continue
        seen.add(pos)
        two = [c for c in range(a) if sum((c + r*a) in pos for r in range(3)) == 2]
        if len(two) < want: continue
        shown += 1
        if shown > 3: break
        lab = "".join("2" if c in two else ("E" if all((c + r*a) not in pos for r in range(3)) else ".") for c in range(a))
        rows = ["".join("#" if r*a + c in pos else ("." if r*a + c < n else " ") for c in range(a)) for r in range(3)]
        starts = sorted(c if (c in pos and c + a in pos) else c + a for c in two)
        print(f"t={t} |S|={len(pos)} a-pair starts {starts}"); print("   " + lab + "   <- 2=two-point E=empty")
        for r in rows: print("   " + r)
