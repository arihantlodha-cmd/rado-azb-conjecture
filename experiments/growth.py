import sys, time
from rado import conj
from core import critical
for a in [int(x) for x in sys.argv[2:]]:
    b = int(sys.argv[1]); N = conj(a, b); t0 = time.time()
    C = critical(a, b, N)
    print(f"b={b} a={a} N={N} |MUS|={len(C)}  ({time.time()-t0:.0f}s)", flush=True)
