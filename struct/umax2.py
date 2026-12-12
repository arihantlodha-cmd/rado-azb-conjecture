"""Faster Umax: binary search on k. For each (a,b): Umax(l) for l in a list, and least l with 2*Umax(l) <= l-1.
Option 'relax': drop b (G1/G2 only require SOME colour class to be a-free / 2a-free)."""
import sys, time
from umax import feasible
def umax(a, b, l):
    lo, hi = 0, l          # feasible(lo) true
    while lo < hi:
        mid = (lo + hi + 1)//2
        if feasible(a, b, l, mid): lo = mid
        else: hi = mid - 1
    return lo
if __name__ == "__main__":
    for arg in sys.argv[1:]:
        a, b = map(int, arg.split(","))
        t0 = time.time(); row = []; l0 = None
        for l in range(2*a, 2*a + b + 24):
            u = umax(a, b, l); row.append(u)
            if l0 is None and 2*u <= l - 1: l0 = l; break
        print(f"a={a} b={b}: Umax(l), l=2a..: {row}  least l0 = {l0} = 2a+{l0-2*a if l0 else None}, 2a+b+?={l0-2*a-b if l0 else None}  {time.time()-t0:.0f}s", flush=True)
