import sys, time
exec(open('llscan.py').read().split('for D in map')[0])
for D in map(int, sys.argv[1:]):
    t0 = time.time(); res = {T: bad(D, T) for T in range(3*D+1, 3*D+7)}
    print(f"D={D}: " + " ".join(f"T={T}:{'SAT' if v else 'unsat'}" for T, v in res.items()) + f"  ({time.time()-t0:.0f}s)", flush=True)
