# sanity checks: (1) Lemma U: unique good 2-colouring of [1,a^2+a] (c(1)=0) for many (a,b);
# (2) reduced problem + "psi uses only 2 colours on [1,M-1]" is UNSAT at positions [0, M+2b].
from math import gcd
from lift import count2
from reduced import inst
def P_(u, k): return 3 * (u - 1) + k + 1
bad = []
pairs = [(a, b) for b in range(2, 7) for a in range(b + 1, 16) if gcd(a, b) == 1 and b*b + a*b < a*a + a + b]
for a, b in pairs:
    M = a*a + a + 1
    c = count2(a, b, M - 1, lim=5)
    S = inst(a, b, M + 2*b)
    # psi on [1,M-1] avoids some colour: encode "colour 2 unused on [1,M-1]" after naming (WLOG by symmetry it is fine
    # to try all three choices of the unused colour)
    ok_any = False
    for k in range(3):
        S = inst(a, b, M + 2*b)
        for u in range(1, M): S.add_clause([-P_(u, k)])
        if S.solve(): ok_any = True
        S.delete()
    print(f"a={a} b={b}: #2-colourings of [1,a^2+a] = {c}; D=M case SAT? {ok_any}", flush=True)
    if c != 1 or ok_any: bad.append((a, b))
print("problems:", bad)
