import sys, time
from azbrange import sat, least
for arg in sys.argv[1:]:
    a, b, D = map(int, arg.split(","))
    t0 = time.time()
    full = least(a, b, D, 10**6, D, 6*(D + 2*a))
    lo, hi = 1, full   # find least L with least(...) == full (UNSAT already at T=full)
    while lo < hi:
        mid = (lo + hi)//2
        if not sat(a, b, D, full, mid): hi = mid
        else: lo = mid + 1
    Lmin = lo
    # does L = Lmin give UNSAT for all larger T too? (monotone, yes). Does L = Lmin-1 allow long configs?
    longer = least(a, b, D, Lmin - 1, full, 3*full)
    print(f"a={a} b={b} D={D}: Tmax={full-1}  least L making T={full} UNSAT: {Lmin} (D={D}, a={a}, L-D={Lmin-D})  with L-1: least UNSAT T={longer}  {time.time()-t0:.0f}s", flush=True)
