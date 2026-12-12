"""No (G): max T such that every f-colour class has at least m elements. Is it bounded (in terms of D)?"""
import sys
from core import Inst
from pysat.card import CardEnc, EncType
def ok(D, T, m):
    I = Inst(50, 3, D, T, G=())
    for k in range(3):
        lits = [I.F(j,k) for j in range(T+1)]
        enc = CardEnc.atleast(lits=lits, bound=m, top_id=I.top, encoding=EncType.seqcounter)
        I.top = max(I.top, enc.nv)
        for c in enc.clauses: I.S.add_clause(c)
    return I.solve()
cap = 150
for D in map(int, sys.argv[2:]):
    m = int(sys.argv[1]); lo, hi = D, cap
    if ok(D, hi, m): print(f"D={D} m={m}: >= cap {cap}", flush=True); continue
    while lo < hi:
        mid = (lo + hi + 1)//2
        if ok(D, mid, m): lo = mid
        else: hi = mid - 1
    print(f"D={D} m={m}: max T = {lo}", flush=True)
