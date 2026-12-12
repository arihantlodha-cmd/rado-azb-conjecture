# control: deletion-MUS sizes in Chang-De Loera-Wesley's regime b >= a+2 (R3 = b^3), where a fixed symbolic set is known to work
import sys, time
from core import critical
a = int(sys.argv[1])
for b in [int(x) for x in sys.argv[2:]]:
    t0 = time.time(); C = critical(a, b, b**3)
    print(f"CDW regime a={a} b={b} N=b^3={b**3} |MUS|={len(C)} ({time.time()-t0:.0f}s)", flush=True)
