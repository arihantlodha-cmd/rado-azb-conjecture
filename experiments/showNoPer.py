import sys
from pysat.solvers import Cadical153
import localNoPer as L
a, b, D, lam, T = map(int, sys.argv[1:6])
# rebuild with model extraction
P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*T + 3*j + k + 1
import types
src = open(L.__file__).read()
