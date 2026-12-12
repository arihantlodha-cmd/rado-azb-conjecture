"""Induction on a: for valid S (param a, span 2a+t, |S|>=a), is there a pair of positions p<q (0<p<q<sigma,
at most one in S) whose deletion (compress) gives S' valid for param a-1?  Then |S| <= |S'|+1 <= a+1 by induction."""
import sys, random
from hlspan import build
from pysat.card import CardEnc, EncType
def valid(S, A):
    D = set(y - x for x in S for y in S if y > x)
    return not any((v + 2*A) in D for v in D)
def comp(S, p, q): return [x - (x > p) - (x > q) for x in S if x != p and x != q]
a = int(sys.argv[1]); samples = int(sys.argv[2]); kmin = a - int(sys.argv[3]); random.seed(21)
for t in range(1, a - 1):
    n = 2*a + t + 1; sig = n - 1; seen = set(); fails = 0; colonly = 0
    for s in range(samples):
        S, x, top = build(a, 10**6, n)
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=kmin, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        ass = [x(i) if random.random() < 0.5 else -x(i) for i in random.sample(range(1, n-1), 4)]
        if not S.solve(assumptions=ass): continue
        P = sorted(i for i in range(n) if S.get_model()[i] > 0)
        if tuple(P) in seen: continue
        seen.add(tuple(P)); Ps = set(P)
        ok = col = False
        for p in range(1, sig):
            for q in range(p + 1, sig):
                if p in Ps and q in Ps: continue
                if valid(comp(P, p, q), a - 1):
                    ok = True
                    if q == p + a: col = True
                    break
            if ok: break
        if not ok:
            fails += 1
            if fails <= 2: print(f"  t={t} NO double deletion: |S|={len(P)} S={P}")
    print(f"a={a} t={t}: {len(seen)} S; no valid double deletion in {fails}", flush=True)
