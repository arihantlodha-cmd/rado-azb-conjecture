import sys
from noident import build, maxlen
a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1
P_ = lambda u, k: 3 * (u - 1) + k + 1
F_ = lambda j, k: 3 * M + 3 * j + k + 1
def col(m, u): return 2 if P_(u, 2) in m else (0 if P_(u, 0) in m else 1)
def fcol(m, j): return next(k for k in range(3) if F_(j, k) in m)
for D in [int(x) for x in sys.argv[3:]]:
    ell = maxlen(a, b, D, M + 2*b + 1, ident=False)
    S = build(a, b, ell, D, ident=False); S.solve(); m = set(l for l in S.get_model() if l > 0)
    psi = ''.join(str(col(m, u)) for u in range(1, min(M, ell + 3) + 1))
    f = ''.join(str(fcol(m, j)) for j in range(ell))
    print(f"D={D} ell={ell} ({ell/a:.2f}a)\n psi={psi}\n f  ={f}", flush=True)
