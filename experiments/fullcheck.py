"""Line Lemma UNSAT check (=> R3 <= N) and SAT one shorter, with colour symmetry broken (psi(b)=0, value precedence)."""
import sys, time
from math import gcd
from reduced import inst
def P_(u, k): return 3 * (u - 1) + k + 1
def run(a, b, L):
    M = a*a + a + 1
    S = inst(a, b, L)
    S.add_clause([P_(b, 0)])
    # value precedence on psi(1), psi(2), ... after b: colour 2 cannot appear before colour 1
    us = [b] + [u for u in range(1, M + 1) if u != b]
    # aux: s_i = "colour 1 used among first i (in order us)"; simple form: psi(u)=2 => some earlier u' has psi=1
    for idx, u in enumerate(us):
        S.add_clause([-P_(u, 2)] + [P_(v, 1) for v in us[:idx]])
    t0 = time.time(); r = S.solve(); S.delete(); return r, time.time() - t0
if __name__ == '__main__':
    for ab in sys.argv[1:]:
        a, b = map(int, ab.split(",")); M = a*a + a + 1
        r1, t1 = run(a, b, M + 2*b); r2, t2 = run(a, b, M + 2*b - 1)
        print(f"a={a} b={b}: positions 0..M+2b {'SAT' if r1 else 'UNSAT'} ({t1:.0f}s); 0..M+2b-1 {'SAT' if r2 else 'UNSAT'} ({t2:.0f}s)", flush=True)
