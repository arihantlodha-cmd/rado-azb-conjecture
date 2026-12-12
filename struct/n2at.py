"""Valid S (span 2a+t, both ends, Delta 2a-free, optional b-free): max number of pairs at distance 2a-t.
If always <= 1 then R(t) = N_t + N_{2a+t} + N_{2a-t} <= 2 and |S| <= a+1 (cyclic count mod 2a)."""
import sys
from hlspan import build
from pysat.card import CardEnc, EncType
def maxN(a, b, t):
    n = 2*a + t + 1; d = 2*a - t
    for k in range(1, n):
        S, x, top = build(a, b, n)
        prs = []
        for i in range(n - d):
            top += 1; p = top; prs.append(p)
            S.add_clause([-p, x(i)]); S.add_clause([-p, x(i+d)])
        enc = CardEnc.atleast(lits=prs, bound=k, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        if not S.solve(): return k - 1
    return n
a = int(sys.argv[1]); b = int(sys.argv[2]) if len(sys.argv) > 2 else 10**6
print(f"a={a} b={b}: max N_(2a-t) for t=1..a-1:", [maxN(a, b, t) for t in range(1, a)], flush=True)
