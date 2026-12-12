"""2-colour window problem: psi on [1,l-1] -> {0,1} with G1 (psi(b),psi(v),psi(v+a)) and G2 (psi(2b),psi(v),psi(v+2a)) restricted to
[1,l-1]; f on [0,l-1] with colours 0,1,2 where colour 2 is FREE; A_c (c=0,1) has no pair at distance u with psi(u)=c.
Umax(l) = max |A_0 u A_1|. Report least l with Umax(l) < l/2, i.e. 2*Umax(l) <= l-1."""
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def feasible(a, b, l, k):
    S = Cadical153()
    P = lambda u: u                     # psi(u)=1 iff var true, u in [1,l-1]
    F = lambda j, c: l + 2*j + c + 1     # f(j)=c for c in {0,1}; neither = colour 2
    top = l + 2*l + 5
    for j in range(l): S.add_clause([-F(j,0), -F(j,1)])
    def lit(u, c): return P(u) if c == 1 else -P(u)
    for (m, w) in ((b, a), (2*b, 2*a)):
        if m >= l: continue
        for v in range(1, l - w):
            for c in (0, 1):
                S.add_clause([-lit(t, c) for t in sorted({m, v, v + w})])
    for i in range(l):
        for j in range(i+1, l):
            for c in (0, 1): S.add_clause([-F(i,c), -F(j,c), -lit(j-i, c)])
    S.add_clause([-P(1)])                # psi(1)=0 by symmetry of colours 0,1
    enc = CardEnc.atleast(lits=[F(j,c) for j in range(l) for c in (0,1)], bound=k, top_id=top, encoding=EncType.seqcounter)
    for cl in enc.clauses: S.add_clause(cl)
    return S.solve()
def umax(a, b, l):
    k = l//3
    while feasible(a, b, l, k+1): k += 1
    return k
for arg in sys.argv[1:]:
    a, b = map(int, arg.split(","))
    t0 = time.time(); res = []
    for l in range(2*a - 4, 2*a + 30):
        u = umax(a, b, l); res.append((l, u))
        if 2*u <= l - 1: break
    print(f"a={a} b={b}: least l with Umax(l) < l/2: {l} = 2a+{l-2*a} (Umax={u});  Umax near 2a: {[(x,y) for x,y in res[-6:]]}  {time.time()-t0:.0f}s", flush=True)
