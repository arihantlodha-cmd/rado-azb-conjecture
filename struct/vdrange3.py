"""Least L such that the window law with (P) for u <= L is UNSAT by T = cap; report least UNSAT T at that L and at L+2."""
import sys, time
from vdrange import sat
def least_T(D, w, L, cap):
    T = w
    while T <= cap and sat(D, w, T, L): T += 1
    return T if T <= cap else None
for arg in sys.argv[1:]:
    D, w = map(int, arg.split(","))
    t0 = time.time(); cap = 8*w
    L = D
    while least_T(D, w, L, cap) is None: L += 1
    print(f"D={D} w={w}: least L = {L} (3D+2={3*D+2}); least UNSAT T at L: {least_T(D,w,L,cap)}, at L+3: {least_T(D,w,L+3,cap)}, full: {least_T(D,w,10**6,cap)} (3w-2={3*w-2}) {time.time()-t0:.0f}s", flush=True)
