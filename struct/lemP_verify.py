"""Lemma P check: for each a and 1<=t<=a-1, max |S| with S in [0,2a+t], 0 and 2a+t in S, Delta(S) ∩ (Delta(S)+2a) = ∅ equals a+1."""
import sys, time
from oddM import maxS
lo, hi = int(sys.argv[1]), int(sys.argv[2])
for a in range(lo, hi + 1):
    t0 = time.time(); bad = []; below = []
    for t in range(1, a):
        m = maxS(2*a, 2*a + t + 1)
        if m > a + 1: bad.append((t, m))
        elif m < a + 1: below.append((t, m))
    print(f"a={a}: {'OK (max <= a+1 for all t)' if not bad else 'VIOLATION ' + str(bad)}; max < a+1 at {below}  {time.time()-t0:.0f}s", flush=True)
