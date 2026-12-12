"""Exact counting bound (Lemma C) for the pure line: for which D does it rule out l = M+2b+1?"""
from math import ceil, gcd
def closes(a, b, D):
    M = a*a + a + 1; l = M + 2*b + 1
    lam = (D - 3) // a + 1          # line-1 length in [1, D-1]: #{j : 1 + a j <= D-1}
    if lam < 5: return False
    w = lam - 3
    s = min(l - D, D)
    if True:
        # |Q cap I| <= |A_c cap I| + |A_c1 cap I|, I of length s: A_c per residue class mod b gaps >= (w+1)b
        qa = b * ceil(ceil(s / b) / (w + 1)); q1 = 2*a + 1
        if s > 2 * (qa + q1): return True
    qa = b * ceil(ceil(l / b) / (w + 1)); q1 = ceil(l / D) * (2*a + 1)
    need = sum((len(range(r, l, D))) // 2 for r in range(D))
    return need > qa + q1
for a in [20, 30, 40, 60, 100, 200]:
    for b in sorted({2, 3, a // 3, int(0.6 * a)}):
        if gcd(a, b) != 1 or not (b*b + a*b < a*a + a + b): continue
        M = a*a + a + 1
        ok = [D for D in range(3, M) if closes(a, b, D)]
        if not ok: print(f"a={a} b={b}: counting never closes"); continue
        lo, hi = min(ok), max(ok)
        gaps = [D for D in range(lo, hi + 1) if not closes(a, b, D)]
        print(f"a={a} b={b} M={M}: closes for D in [{lo}, {hi}] ({lo/a:.1f}a .. M-{M-hi} = M-{(M-hi)/a:.1f}a), holes inside: {len(gaps)}")
