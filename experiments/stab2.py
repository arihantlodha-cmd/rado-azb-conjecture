# number of good 2-colourings of [1,K] (normalised c(1)=0) as K grows; and whether all agree with canonical psi on [1,K]
import sys
from lift import count2, canon_psi
from pysat.solvers import Cadical153
from rado import triples
a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1
for K in [int(x) for x in sys.argv[3:]]:
    c = count2(a, b, K, lim=100000)
    print(f"a={a} b={b} K={K}: #good 2-colourings (c(1)=0) = {c}", flush=True)
