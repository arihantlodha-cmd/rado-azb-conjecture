"""For each L: least T such that the window law (every w-window has all 3 colours) with (P) only for u <= L is UNSAT."""
import sys, time
from vdrange import sat
D, w = int(sys.argv[1]), int(sys.argv[2])
for L in map(int, sys.argv[3:]):
    t0 = time.time(); T = w; cap = 14*w
    while T <= cap and sat(D, w, T, L): T += 1
    print(f"D={D} w={w} L={L}: least UNSAT T = {T if T<=cap else '>'+str(cap)}  (T/w={T/w:.2f}) {time.time()-t0:.0f}s", flush=True)
