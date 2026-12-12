"""Local instance as in localD.py, but psi only has to avoid the (E)-triples (bw, v, v+aw) with w <= W.
Prints the max number of f-positions T+1 for each W (W=0 means no goodness at all), capped at 12a."""
import sys
from pysat.solvers import Cadical153
def sat(a, b, D, T, W):
    P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*T + 3*j + k + 1
    S = Cadical153()
    for u in range(1, T+1): S.add_clause([P(u,0), P(u,1), P(u,2)])
    for j in range(T+1): S.add_clause([F(j,0), F(j,1), F(j,2)])
    for w in range(1, W+1):
        if b*w > T: break
        for v in range(1, T - a*w + 1):
            tr = sorted({b*w, v, v + a*w})
            for k in range(3): S.add_clause([-P(t,k) for t in tr])
    for i in range(T+1):
        for j in range(i+1, T+1):
            for k in range(3): S.add_clause([-F(i,k), -F(j,k), -P(j-i,k)])
    for u in range(1, D): S.add_clause([-P(u,2)])
    S.add_clause([P(D,2)])
    for k in (0,1): S.add_clause([P(u,k) for u in range(1, D)])
    r = S.solve(); S.delete(); return r
def maxT(a, b, D, W, hi):
    lo = D
    if sat(a, b, D, hi, W): return hi
    while lo < hi:
        mid = (lo + hi + 1)//2
        if sat(a, b, D, mid, W): lo = mid
        else: hi = mid - 1
    return lo
if __name__ != "__main__": pass
else:
  a, b = int(sys.argv[1]), int(sys.argv[2]); Ws = [int(x) for x in sys.argv[3].split(",")]
  for D in [int(x) for x in sys.argv[4:]]:
      out = []
      for W in Ws:
          t = maxT(a, b, D, W, 12*a); out.append(f"W={W}:{t+1}{'(cap)' if t >= 12*a else ''}")
      print(f"a={a} b={b} D={D} (D+2a+max(8,b+2) = {D+2*a+max(8,b+2)}): " + " ".join(out), flush=True)
