"""Case (L,H) at window n: S in [0,n), Delta(S) has no two elements at distance a, and Delta(S) avoids [a+1, n-1-a]. Max |S|?"""
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def maxS(a, n):
    best = 0
    for k in range(a, n + 1):
        S = Cadical153(); x = lambda i: i + 1; top = n; d = {}
        for u in range(1, n):
            top += 1; d[u] = top; pairs = []
            for i in range(n - u):
                top += 1; p = top; pairs.append(p)
                S.add_clause([-p, x(i)]); S.add_clause([-p, x(i+u)]); S.add_clause([p, -x(i), -x(i+u)])
            S.add_clause([-d[u]] + pairs)
            for p in pairs: S.add_clause([d[u], -p])
        for v in range(1, n - a): S.add_clause([-d[v], -d[v + a]])
        for v in range(a + 1, n - a): S.add_clause([-d[v]])
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=k, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        if S.solve(): best = k
        else: break
    return best
for a in map(int, sys.argv[1:]):
    print(f"a={a}: n=3a -> {maxS(a, 3*a)} (a+2={a+2});  n=2a+11 -> {maxS(a, 2*a + 11)}", flush=True)
