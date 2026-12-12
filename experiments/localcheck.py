"""Small-D local instance for one pair (a,b): psi on [1,T] good (triples inside [1,T]), f on [0,T] with (P),
psi uses all three colours on [1, 9a-1]. Value-precedence symmetry breaking on psi. UNSAT => no good colouring of [1,N]
has D < 9a (it is a sub-instance of the Line Lemma since T <= L). T defaults to 12a."""
import sys, time
from pysat.solvers import Cadical153
from rado import triples
def local_unsat(a, b, T, Dmax):
    P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*T + 3*j + k + 1
    S = Cadical153()
    for u in range(1, T+1): S.add_clause([P(u,0), P(u,1), P(u,2)])
    for j in range(T+1): S.add_clause([F(j,0), F(j,1), F(j,2)])
    for tr in triples(a, b, T):
        for k in range(3): S.add_clause([-P(t,k) for t in tr])
    for i in range(T+1):
        for j in range(i+1, T+1):
            for k in range(3): S.add_clause([-F(i,k), -F(j,k), -P(j-i,k)])
    for k in range(3): S.add_clause([P(u,k) for u in range(1, Dmax)])
    # value precedence: psi(1)=0; colour 2 used only after colour 1 has been used
    S.add_clause([P(1,0)])
    for u in range(2, T+1): S.add_clause([-P(u,2)] + [P(v,1) for v in range(1, u)])
    r = S.solve(); S.delete(); return not r
for spec in sys.argv[1:]:
    a, b = map(int, spec.split(",")[:2]); T = int(spec.split(",")[2]) if spec.count(",") == 2 else 12*a
    t0 = time.time(); u = local_unsat(a, b, T, 9*a)
    print(f"a={a} b={b} T={T}: {'UNSAT' if u else 'SAT'} ({time.time()-t0:.1f}s)", flush=True)
