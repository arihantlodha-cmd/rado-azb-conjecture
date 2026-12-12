import sys
from hlspan import maxS
a = int(sys.argv[1]); t0, t1 = int(sys.argv[2]), int(sys.argv[3])
print(f"a={a}: t, max|S| (span 2a+t, Delta 2a-free):", [(t, maxS(a, 10**6, 2*a + t + 1)) for t in range(t0, t1 + 1)], flush=True)
