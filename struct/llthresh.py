"""T*(D): largest T <= 5D with both colours 0,1 occurring >=3 times in [2,T-2]."""
import sys
exec(open('llscan.py').read().split('for D in map')[0])
for D in map(int, sys.argv[1:]):
    sats = [T for T in range(10, 5*D + 1) if bad(D, T)]
    print(f"D={D}: SAT for T in {sats[:3]}..{sats[-3:]} ({len(sats)} values); T* = {sats[-1] if sats else None} = {sats[-1]/D if sats else 0:.2f} D", flush=True)
