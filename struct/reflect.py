"""Test: for every valid S (span 2a+t, both ends, Delta 2a-free), is there an odd c with
rho(c) = #{x<y in S: x+y = c mod 2a} <= 1 ?  (Then |S| <= a+1 by the reflection matching x <-> c-x on Z_2a.)
SAT: valid S and rho(c) >= 2 for all odd c."""
import sys, itertools
from hlspan import build
from pysat.card import CardEnc, EncType
def test(a, t, need=2):
    n = 2*a + t + 1
    S, x, top = build(a, 10**6, n)
    for c in range(1, 2*a, 2):
        prs = []
        for i in range(n):
            for j in range(i+1, n):
                if (i + j) % (2*a) == c:
                    top += 1; p = top; prs.append(p)
                    S.add_clause([-p, x(i)]); S.add_clause([-p, x(j)])
        if len(prs) < need: return "UNSAT(trivial)"
        enc = CardEnc.atleast(lits=prs, bound=need, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv)
        for cl in enc.clauses: S.add_clause(cl)
    if S.solve():
        m = set(v for v in S.get_model() if v > 0)
        return "SAT " + "".join("#" if x(i) in m else "." for i in range(n))
    return "UNSAT"
a = int(sys.argv[1])
for t in range(1, a):
    print(a, t, test(a, t), flush=True)
