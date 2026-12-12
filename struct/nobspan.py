"""Drop the b condition: S subset [0,2a+t] with both ends, Delta(S) 2a-free. Max |S| per t."""
import sys
from hlspan import maxS
for a in map(int, sys.argv[1:]):
    out = [maxS(a, 10**6, 2*a + t + 1) for t in range(1, a)]
    print(f"a={a}: max|S| for span 2a+t, t=1..a-1: {out}", flush=True)
