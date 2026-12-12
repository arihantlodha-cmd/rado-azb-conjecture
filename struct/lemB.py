"""Lemma B check: with (G) for w<=2, max T such that f on [0,T] misses some colour entirely.
Claimed bound: T < max(3D-2, 2D+2a+2)."""
import sys
from core import Inst
def ok(a, b, D, T):
    for z in range(3):
        I = Inst(a, b, D, T, G=(1, 2))
        for j in range(T+1): I.S.add_clause([-I.F(j, z)])
        if I.solve(): return True
    return False
def maxT(a, b, D, hi):
    if ok(a, b, D, hi): return hi
    lo = D - 1
    while lo < hi:
        mid = (lo + hi + 1)//2
        if ok(a, b, D, mid): lo = mid
        else: hi = mid - 1
    return lo
for a, b in [(16, 3), (16, 5), (20, 7), (13, 4)]:
    out = []
    for D in (3, 5, 8, 12, 20, 30, 45, 60):
        if D >= 4.5*a: continue
        t = maxT(a, b, D, 12*a); bd = max(3*D-2, 2*D+2*a+2)
        out.append(f"D={D}:{t}{'!' if t >= bd else ''}/{bd}")
    print(f"a={a} b={b}:", ' '.join(out), flush=True)
