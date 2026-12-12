"""Umax(n) split by (psi(b), psi(2b)) with psi(1)=0 fixed; also which colour is heavy in the optimum."""
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def build(a, b, l, k, kb, k2b):
    S = Cadical153()
    P = lambda u: u
    F = lambda j, c: l + 2*j + c + 1
    top = 3*l + 5
    lit = lambda u, c: P(u) if c == 1 else -P(u)
    for j in range(l): S.add_clause([-F(j,0), -F(j,1)])
    for (m, w) in ((b, a), (2*b, 2*a)):
        if m >= l: continue
        for v in range(1, l - w):
            for c in (0, 1): S.add_clause([-lit(t, c) for t in sorted({m, v, v + w})])
    for i in range(l):
        for j in range(i+1, l):
            for c in (0, 1): S.add_clause([-F(i,c), -F(j,c), -lit(j-i, c)])
    S.add_clause([-P(1)]); S.add_clause([lit(b, kb)]); S.add_clause([lit(2*b, k2b)])
    enc = CardEnc.atleast(lits=[F(j,c) for j in range(l) for c in (0,1)], bound=k, top_id=top, encoding=EncType.seqcounter)
    for cl in enc.clauses: S.add_clause(cl)
    return S, F
def umax(a, b, l, kb, k2b):
    lo, hi, best = 0, l, None
    while lo < hi:
        mid = (lo + hi + 1)//2
        S, F = build(a, b, l, mid, kb, k2b)
        if S.solve():
            lo = mid; m = set(x for x in S.get_model() if x > 0)
            best = (sum(F(j,0) in m for j in range(l)), sum(F(j,1) in m for j in range(l)))
        else: hi = mid - 1
    return lo, best
if __name__ == "__main__":
 for arg in sys.argv[1:]:
     a, b, l = map(int, arg.split(","))
     t0 = time.time(); out = []
     for kb in (0, 1):
         for k2b in (0, 1):
             u, best = umax(a, b, l, kb, k2b)
             out.append(f"psi(b)={kb},psi(2b)={k2b}: {u} (|A0|,|A1|)={best}")
     print(f"a={a} b={b} n={l} [(n-1)/2={(l-1)//2}]: " + " | ".join(out) + f"  {time.time()-t0:.0f}s", flush=True)
