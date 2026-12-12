"""Dense regime (no G): every window of h=3D positions has all 3 colours. Max n, and print an extremal config."""
import sys
from core import Inst
def ok(D, T, h):
    I = Inst(50, 3, D, T, G=())
    for s in range(0, T + 2 - h):
        for k in range(3): I.S.add_clause([I.F(j,k) for j in range(s, s+h)])
    r = I.solve(); return r, (I if r else None)
for D in map(int, sys.argv[1:]):
    h = 3*D; lo, hi = h, 12*D
    while lo < hi:
        mid = (lo + hi + 1)//2
        if ok(D, mid, h)[0]: lo = mid
        else: hi = mid - 1
    r, I = ok(D, lo, h)
    print(f"D={D} h={h}: max n = {lo} ({lo/D:.2f} D)", flush=True)
    if I:
        print("  f:", ''.join(map(str, I.f)))
        for k in range(3):
            A = [j for j in range(lo+1) if I.f[j] == k]
            print(f"  A_{k} ({len(A)}):", A if len(A) < 12 else f"{A[:6]}...")
