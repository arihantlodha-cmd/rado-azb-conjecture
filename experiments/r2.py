from pysat.solvers import Cadical153
from rado import triples, in_range
def r2(a, b, hi=5000):
    n = 1
    while n < hi:
        S = Cadical153()
        for T in triples(a, b, n):
            S.add_clause([t for t in T]); S.add_clause([-t for t in T])   # var t true = colour 1
        ok = S.solve(); S.delete()
        if not ok: return n
        n += 1
    return None
for b in (3, 4, 5):
    for a in range(b + 1, b + 12):
        if in_range(a, b):
            v = r2(a, b); print(f"a={a} b={b} R2={v}  a^2+a={a*a+a} a^2+a+2b+1={a*a+a+2*b+1} (a+1)^2={(a+1)**2} ab+...: {v - a*a if v else None}", flush=True)
