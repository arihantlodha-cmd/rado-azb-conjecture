"""SAT search for counterexamples to Lemma S (a),(b),(c) on good 2-colourings of [1,K] with psi(b)=0 (=c)."""
import sys
from math import gcd
from pysat.solvers import Cadical153
from rado import triples
def base(a, b, K):
    P = lambda u: u                      # var u true <=> psi(u) = c' (colour 1); false <=> c (colour 0)
    S = Cadical153()
    for tr in triples(a, b, K):
        S.add_clause([P(t) for t in tr]); S.add_clause([-P(t) for t in tr])
    S.add_clause([-P(b)])
    return S
def lines(a, K):
    return [[r + a*j for j in range((K - r)//a + 1)] for r in range(1, a + 1)]
bad = 0
for a in range(5, int(sys.argv[1]) + 1):
    for b in range(2, a):
        if gcd(a, b) != 1 or b*b + a*b >= a*a + a + b: continue
        for K in range(4*a + 2, min(a*a + a, 10*a) + 1):
            lam = (K - 1)//a + 1
            if lam < 5: continue
            # (a): p <= lam-3, i.e. psi(bd)=c' for some d <= lam-3 with bd <= K
            S = base(a, b, K)
            S.add_clause([d*b for d in range(1, lam - 2) if d*b <= K])
            if S.solve(): bad += 1; print("(a) p>=lam-2 fails", a, b, K)
            S.delete()
            # (a): three c's on one line
            for ln in lines(a, K):
                for i in range(len(ln)):
                    for j in range(i + 1, len(ln)):
                        for k in range(j + 1, len(ln)):
                            S = base(a, b, K); S.add_clause([-ln[i]]); S.add_clause([-ln[j]]); S.add_clause([-ln[k]])
                            if S.solve(): bad += 1; print("(a) 3 c's on a line", a, b, K, ln[i], ln[j], ln[k])
                            S.delete()
            # (b): d0 = a//b + 1 with b*d0 > a: if psi(b*e)=c for all e <= d0 (so d0 < p), then p >= lam - 1
            d0 = a//b + 1
            if d0*b <= K and lam - 2 >= 1:
                S = base(a, b, K)
                for e in range(1, d0 + 1): S.add_clause([-(e*b)])
                S.add_clause([d*b for d in range(1, lam - 1) if d*b <= K])     # some d <= lam-2 has psi(bd)=c'
                if S.solve(): bad += 1; print("(b) fails", a, b, K)
                S.delete()
print("counterexamples:", bad)
