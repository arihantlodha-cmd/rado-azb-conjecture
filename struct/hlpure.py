"""Pure case-HL set problem: S in [0,n-1], no two points at distance b, Delta(S) 2a-free (no v with v, v+2a in Delta(S)).
Max |S| by SAT (difference indicator variables)."""
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def maxS(a, b, n):
    def feas(k):
        S = Cadical153(); x = lambda i: i + 1; top = n
        d = {}
        for u in range(1, n):
            top += 1; d[u] = top
            pairs = []
            for i in range(n - u):
                top += 1; p = top; pairs.append(p)
                S.add_clause([-p, x(i)]); S.add_clause([-p, x(i+u)]); S.add_clause([p, -x(i), -x(i+u)])
            S.add_clause([-d[u]] + pairs)
            for p in pairs: S.add_clause([d[u], -p])
        for i in range(n - b): S.add_clause([-x(i), -x(i+b)])
        for v in range(1, n - 2*a): S.add_clause([-d[v], -d[v + 2*a]])
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=k, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        return S.solve()
    lo, hi = 1, n
    while lo < hi:
        mid = (lo + hi + 1)//2
        if feas(mid): lo = mid
        else: hi = mid - 1
    return lo
for arg in sys.argv[1:]:
    a, b = map(int, arg.split(","))
    t0 = time.time(); m = maxS(a, b, 3*a)
    print(f"a={a} b={b} n=3a: max|S| = {m}  (1.5a-4.5 = {1.5*a-4.5})  margin {1.5*a-4.5-m:.1f}  {time.time()-t0:.0f}s", flush=True)
