"""Generalised Lemma P: S subset [0,N], ends in S, Delta(S) disjoint from Delta(S)+M (M any integer), M < N < 1.5M.
Max |S| per N."""
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def build(M, n):
    S = Cadical153(); x = lambda i: i + 1; top = n; d = {}
    for u in range(1, n):
        top += 1; d[u] = top; pairs = []
        for i in range(n - u):
            top += 1; p = top; pairs.append(p)
            S.add_clause([-p, x(i)]); S.add_clause([-p, x(i+u)]); S.add_clause([p, -x(i), -x(i+u)])
        S.add_clause([-d[u]] + pairs)
        for p in pairs: S.add_clause([d[u], -p])
    for v in range(1, n - M): S.add_clause([-d[v], -d[v + M]])
    if M < n: S.add_clause([-d[M]]) if False else None
    S.add_clause([x(0)]); S.add_clause([x(n-1)])
    return S, x, top
def maxS(M, n):
    lo, hi = 2, n
    while lo < hi:
        mid = (lo + hi + 1)//2
        S, x, top = build(M, n)
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=mid, top_id=top, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        if S.solve(): lo = mid
        else: hi = mid - 1
    return lo
if __name__ == "__main__":
  for M in map(int, sys.argv[1:]):
      res = [(N, maxS(M, N + 1)) for N in range(M + 1, (3*M)//2 + 1)]
      print(f"M={M} (bound M/2+1={M/2+1}): (N, max|S|) =", res, flush=True)
