"""Exhaustive scan of the Rigidity Lemma (margin D): for each D and every T in [2D+8, 8D], is there a config with
every colour >= 3 times in [D, T-D]?  Prints any counterexample."""
import sys, time
sys.argv = ['x', '1']
exec(open('rigid2.py').read().split("mult = float")[0])
t0 = time.time()
for D in range(3, 15):
    bad = [T for T in range(2*D + 8, 8*D + 1) if ok(D, T, D)]
    print(f"D={D}: T in [{2*D+8},{8*D}] counterexamples: {bad}  ({time.time()-t0:.0f}s)", flush=True)
