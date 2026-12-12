import sys
from redD import build
a, b, D, ell = map(int, sys.argv[1:5]); M = a*a + a + 1
P_ = lambda u, k: 3 * (u - 1) + k + 1
F_ = lambda j, k: 3 * M + 3 * j + k + 1
S = build(a, b, ell, D)
for sol in range(int(sys.argv[5]) if len(sys.argv) > 5 else 2):
    if not S.solve(): print("UNSAT"); break
    m = set(l for l in S.get_model() if l > 0)
    psi = [next(k for k in range(3) if P_(u, k) in m) for u in range(1, M + 1)]
    f = [next(k for k in range(3) if F_(j, k) in m) for j in range(ell)]
    u1 = pow(b, -1, a); j1 = (b * u1 - 1) // a
    print(f"psi[1..{min(M,3*a)}] = {''.join(map(str, psi[:3*a]))}")
    print(f"psi on owners line u1+am (m=0..): {''.join(str(psi[u1 + a*mm - 1]) for mm in range(a + 1) if u1 + a*mm <= M)}")
    print(f"psi(b d), d=1..: {''.join(str(psi[b*d - 1]) for d in range(1, M // b + 1))}")
    print(f"f[0..{ell-1}] = {''.join(map(str, f))}   (owners at j = {j1} mod {b})")
    S.add_clause([-F_(j, f[j]) for j in range(ell)])
