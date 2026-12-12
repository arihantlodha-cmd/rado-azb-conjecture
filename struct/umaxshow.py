import sys
from umaxcase import build
a, b, l, k = map(int, sys.argv[1:5])
for kb in (0, 1):
    for k2b in (0, 1):
        S, F = build(a, b, l, k, kb, k2b)
        if S.solve():
            m = set(x for x in S.get_model() if x > 0)
            f = "".join("0" if F(j,0) in m else "1" if F(j,1) in m else "." for j in range(l))
            psi = "".join("1" if u in m else "0" for u in range(1, l))
            print(f"psi(b)={kb} psi(2b)={k2b}: f={f}\n   psi={psi}")
        else: print(f"psi(b)={kb} psi(2b)={k2b}: none with {k}")
