import random, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def build(D, T, extra=(), card=None):
    s = Cadical153(); top = [0]
    def new(): top[0] += 1; return top[0]
    F = [[new() for k in range(3)] for x in range(T + 1)]
    P = [None] + [[new() for k in range(3)] for u in range(1, T + 1)]
    for X in F + P[1:]:
        s.add_clause(X); [s.add_clause([-X[i], -X[j]]) for i in range(3) for j in range(i+1, 3)]
    for u in range(1, D): s.add_clause([-P[u][2]])
    s.add_clause([P[D][2]]); s.add_clause([P[u][0] for u in range(1, D)]); s.add_clause([P[u][1] for u in range(1, D)])
    for i in range(T + 1):
        for j in range(i + 1, T + 1):
            for k in range(3): s.add_clause([-F[i][k], -F[j][k], -P[j - i][k]])
    return s, F, P, top
def decode(s, F, P, T):
    m = set(v for v in s.get_model() if v > 0)
    return [next(k for k in range(3) if F[x][k] in m) for x in range(T + 1)], [None] + [next(k for k in range(3) if P[u][k] in m) for u in range(1, T + 1)]
def check(f, psi, D, T):
    """verify per-delta S bound and triple bound for every colour and every triple; return min slack of final inequality"""
    A = [[x for x in range(T + 1) if f[x] == k] for k in range(3)]
    worst = None
    for l in range(3):
        c, c2 = [k for k in range(3) if k != l]
        # avoided distances
        def mind(k): 
            for d in range(1, T + 1):
                if all(not (f[x] == k and f[x + d] == k) for x in range(T + 1 - d)): return d
            return T + 1
        dmax = max(mind(c), mind(c2)); n = len(A[l]); Al = set(A[l])
        def S(dl):
            return sum(1 for x in range(T + 1 - dl) if f[x] == f[x + dl] and f[x] != l)
        Pl = A[l]
        for i in range(len(Pl)):
            for j in range(i + 1, len(Pl)):
                dl = Pl[j] - Pl[i]
                bound = dmax + sum(1 for y in Al if y <= T - dl) + sum(1 for y in Al if y >= dl)
                assert S(dl) <= bound, ("S bound fails", l, dl, S(dl), bound)
                for k in range(j + 1, len(Pl)):
                    d1, d2, d3 = Pl[j] - Pl[i], Pl[k] - Pl[j], Pl[k] - Pl[i]
                    lhs = T - d3 + 1
                    rhs = 3 * dmax + 9 * n
                    tight = sum(1 for x in range(T - d3 + 1) if x in Al or x + d1 in Al or x + d3 in Al) + S(d1) + S(d2) + S(d3)
                    assert lhs <= tight, ("triple bound fails", l, (Pl[i], Pl[j], Pl[k]))
                    sl = rhs - lhs
                    if worst is None or sl < worst[0]: worst = (sl, l, (Pl[i], Pl[j], Pl[k]), n, dmax, tight - lhs)
    return worst
if __name__ == "__main__":
    rng = random.Random(5); overall = None
    for D in range(3, 9):
        for T in [3*D, 4*D, 5*D, 6*D + 3]:
            s, F, P, top = build(D, T)
            for it in range(25):
                # randomize phases
                s.set_phases([v if rng.random() < 0.5 else -v for v in range(1, top[0] + 1)])
                if not s.solve(): print("UNSAT", D, T); break
                f, psi = decode(s, F, P, T)
                w = check(f, psi, D, T)
                if w and (overall is None or w[0] < overall[0]): overall = (w[0], D, T, w)
                s.add_clause([-F[x][f[x]] for x in range(T + 1)])  # block this f
        print("D", D, "ok; min slack so far", overall, flush=True)
