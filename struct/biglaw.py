"""Window law for w >> D: least T with UNSAT (every w-window has all 3 colours), using (P) for u <= L (default all)."""
import sys, time
from vdrange import sat
for arg in sys.argv[1:]:
    D, w = map(int, arg.split(","))
    t0 = time.time()
    T = 3*w - 1
    r = sat(D, w, T, 10**6)
    print(f"D={D} w={w} (w/D={w/D:.1f}): T=3w-1={T} {'SAT  <-- COUNTEREXAMPLE' if r else 'UNSAT ok'}  {time.time()-t0:.0f}s", flush=True)
