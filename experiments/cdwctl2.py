import sys, time
from core import critical
for ab in sys.argv[1:]:
    a, b = map(int, ab.split(",")); t0 = time.time(); C = critical(a, b, b**3)
    print(f"CDW regime a={a} b={b} N=b^3={b**3} |MUS|={len(C)} ({time.time()-t0:.0f}s)", flush=True)
