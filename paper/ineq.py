"""Check the explicit inequalities behind Theorem F (a >= A0): near-M (B'2) count and the middle-range counting."""
from math import gcd, ceil, floor
def nearM_ok(a, b):
    # worst case over D in [M-9a, M-1]: smallest D gives worst multiples term; count uses m1 >= a-9
    M = a*a + a + 1; D = M - 9*a
    avail = a - 10 - ceil((a + 1) / b)
    bad = 22 + max(0, 2*a + 2 - (D - 1) // b)      # (D-1)//b <= (a^2-8a)/b roughly; conservative floor
    return avail > bad and 26*a < (a*a - 9*a)       # also (B'1) needs 26b <= K - a
def middle_ok(a, b):
    # D in [9a, M-9a]: s = min(D, l-D) >= 9a, w+1 >= 7, need s > 2*(b*ceil(ceil(s/b)/7) + 2a + 1) for all s >= 9a
    for s in range(9*a, 12*a):     # RHS grows like 2s/7, so checking a window of s suffices
        if not s > 2*(b*ceil(ceil(s/b)/7) + 2*a + 1): return False
    return True
bad = []
for a in range(100, 3001):
    for b in range(2, a):
        if gcd(a, b) == 1 and b*b + a*b < a*a + a + b:
            if not (nearM_ok(a, b) and middle_ok(a, b)): bad.append((a, b))
print("failures for 100 <= a <= 3000:", bad[:20], len(bad))
lo = min(a for a in range(20, 101) if all(nearM_ok(a2, b) and middle_ok(a2, b) for a2 in range(a, 101) for b in range(2, a2) if gcd(a2, b) == 1 and b*b + a2*b < a2*a2 + a2 + b))
print("inequalities hold for all a in [", lo, ", 3000]")
