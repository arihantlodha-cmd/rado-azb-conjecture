"""Window law sweep. A: D=3..10, every w with 2D <= w <= 20D (step 1 up to 8D, then step D//2+1), T=3w-1, all distances.
B: D=19..26, w in {2D, 3D-1, 3D}, T=3w-1, (P) only for u <= 2w (a relaxation, so UNSAT is still a proof)."""
import sys, time
from vdrange import sat
part = sys.argv[1]
if part == "A":
    for D in range(3, 11):
        ws = list(range(2*D, 8*D+1)) + list(range(8*D+1, 20*D+1, D//2+1))
        t0 = time.time(); bad = [w for w in ws if sat(D, w, 3*w-1, 10**6)]
        print(f"A D={D}: {len(ws)} values of w in [2D,20D]: counterexamples {bad}  {time.time()-t0:.0f}s", flush=True)
else:
    for D in range(19, 27):
        for w in (2*D, 3*D-1, 3*D):
            t0 = time.time(); r = sat(D, w, 3*w-1, 2*w)
            print(f"B D={D} w={w}: {'SAT (relaxed; inconclusive)' if r else 'UNSAT ok'}  {time.time()-t0:.0f}s", flush=True)
