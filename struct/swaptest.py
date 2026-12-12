# SAT search for counterexamples to the three-point lemma:
# valid (f,psi) on [0,T] (no i<j with f(i)=f(j)=psi(j-i); psi([1,D-1])={0,1}, psi(D)=2),
# colour l with points p<q<r, |A_l| = n, and T-(r-p)+1 > 3*dmax + 9n  (dmax = D, or D-1 if l=2).
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def search(D, T, l, p, q, r, nmax):
    s = Cadical153(); top = [0]
    def new(): top[0] += 1; return top[0]
    F = [[new() for k in range(3)] for x in range(T + 1)]
    P = [None] + [[new() for k in range(3)] for u in range(1, T + 1)]
    for x in range(T + 1):
        s.add_clause(F[x]); [s.add_clause([-F[x][i], -F[x][j]]) for i in range(3) for j in range(i+1, 3)]
    for u in range(1, T + 1):
        s.add_clause(P[u]); [s.add_clause([-P[u][i], -P[u][j]]) for i in range(3) for j in range(i+1, 3)]
    for u in range(1, D): s.add_clause([-P[u][2]])
    s.add_clause(P[D][2]) if False else s.add_clause([P[D][2]])
    s.add_clause([P[u][0] for u in range(1, D)]); s.add_clause([P[u][1] for u in range(1, D)])
    for i in range(T + 1):
        for j in range(i + 1, T + 1):
            for k in range(3): s.add_clause([-F[i][k], -F[j][k], -P[j - i][k]])
    for x in (p, q, r): s.add_clause([F[x][l]])
    enc = CardEnc.atmost(lits=[F[x][l] for x in range(T + 1)], bound=nmax, top_id=top[0], encoding=EncType.seqcounter)
    for cl in enc.clauses: s.add_clause(cl)
    ok = s.solve()
    if ok:
        m = set(v for v in s.get_model() if v > 0)
        f = [next(k for k in range(3) if F[x][k] in m) for x in range(T + 1)]
        psi = [next(k for k in range(3) if P[u][k] in m) for u in range(1, T + 1)]
        return f, psi
    return None
if __name__ == "__main__":
    tested = 0
    for D in range(3, 8):
        for T in range(3*D, 3*D + 40, 3):
            for l in range(3):
                dmax = D if l < 2 else D - 1
                for d1 in range(1, 6):
                    for d2 in range(1, 6):
                        p = T // 2 - (d1 + d2) // 2; q = p + d1; r = q + d2; d3 = d1 + d2
                        # largest n with T-d3+1 > 3*dmax + 9n
                        nmax = (T - d3 + 1 - 3*dmax - 1) // 9
                        if nmax < 3: continue
                        tested += 1
                        res = search(D, T, l, p, q, r, nmax)
                        if res:
                            print("COUNTEREXAMPLE", D, T, l, (p, q, r), nmax, res, flush=True); sys.exit()
        print(f"D={D} done, {tested} instances, none violate", flush=True)
