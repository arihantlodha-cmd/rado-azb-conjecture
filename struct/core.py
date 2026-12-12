"""Flexible local instance. psi on [1,T], f on [0,T]; (P) for all pairs; psi uses colours 0,1 on [1,D-1] (both) and 2 at D.
G = list of w for which (bw, v, v+aw) triples are forbidden in psi (empty = no (G))."""
from pysat.solvers import Cadical153
class Inst:
    def __init__(s, a, b, D, T, G=(1, 2)):
        s.a, s.b, s.D, s.T = a, b, D, T
        s.S = Cadical153(); s.top = 6*T + 10
        P, F = s.P, s.F
        for u in range(1, T+1):
            s.S.add_clause([P(u,0), P(u,1), P(u,2)])
            for k in range(3):
                for l in range(k+1, 3): s.S.add_clause([-P(u,k), -P(u,l)])
        for j in range(T+1):
            s.S.add_clause([F(j,0), F(j,1), F(j,2)])
            for k in range(3):
                for l in range(k+1, 3): s.S.add_clause([-F(j,k), -F(j,l)])
        for w in G:
            for v in range(1, T - a*w + 1):
                tr = sorted({b*w, v, v + a*w})
                if b*w > T: continue
                for k in range(3): s.S.add_clause([-P(t,k) for t in tr])
        for i in range(T+1):
            for j in range(i+1, T+1):
                for k in range(3): s.S.add_clause([-F(i,k), -F(j,k), -P(j-i,k)])
        for u in range(1, D): s.S.add_clause([-P(u,2)])
        s.S.add_clause([P(D,2)])
        for k in (0,1): s.S.add_clause([P(u,k) for u in range(1, D)])
    def P(s, u, k): return 3*(u-1) + k + 1
    def F(s, j, k): return 3*s.T + 3*j + k + 1
    def new(s):
        s.top += 1; return s.top
    def solve(s, assum=()):
        r = s.S.solve(assumptions=list(assum))
        if r:
            m = set(x for x in s.S.get_model() if x > 0)
            s.psi = [None] + [next(k for k in range(3) if s.P(u,k) in m) for u in range(1, s.T+1)]
            s.f = [next(k for k in range(3) if s.F(j,k) in m) for j in range(s.T+1)]
        return r
