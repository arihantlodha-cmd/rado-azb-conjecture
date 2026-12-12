# Rado numbers: AZB Conjecture 1.1 (upper bound)

Target: for coprime a > b >= 3 with a^2 + a + b > b^2 + ab,
R3(a x + b y = b z) = N(a,b) = a^3 + a^2 + (2b+1) a + 1     (Ahmed-Zaman-Bright, arXiv 2505.12085, Conj 1.1)
Lower bound: AZB Thm 1.3. Upper bound: OPEN (as of 2026-12-11; checked Semantic Scholar citers, Zenodo).
Equivalent form: b(z - y) = a x, i.e. Chang-De Loera-Wesley's A(x - y) = B z with A = b, B = a, in the regime B > A
(CDW proved A >= B + 2 with a 40645-polynomial symbolic SAT certificate; the polynomials are unpublished).
Related: Conj 1.2 (a x + a y = b z = a^3 b): lower bound by Zhiyuan Wu (Zenodo 25016133, 9 Dec 2026).

Solutions: gcd(a,b)=1 forces x = b u, z = y + a u. A colouring is good iff no {b u, y, y + a u} is monochromatic.

## Established computationally (2026-12-11)
- rado.py: N-1 SAT, N UNSAT for (5,3) (7,3) (7,4) (8,3) (8,5) (reproduces AZB).
- R2 (2 colours) = a^2 + a + 1 =: M in this regime (r2.py, b = 3,4,5, many a). So N = a M + 2ab + 1.
- Explicit good colouring of [1, N-1] (canon.py), verified for ALL 165 in-range pairs with b <= 11, a < 40:
    colour 0: t >= N - ab;  or b !| t and t < ab;  or b^2 | t and t <= a b^2
    colour 1: b | t and t <= b(a^2 + a)   (other than the colour-0 ones)
    colour 2: everything else (essentially the interval [ab+1, N-ab-1]).
  Colour 2 forbids differences a u for u >= a^2 + a + 1, and its span N - 2ab - 2 < a(a^2+a+1): this is why N is exact.
- Extremal colourings are rigid: of 300 enumerated good colourings of [1, N-1], only 9-19 elements vary (backbone.py, probe.py).
- Forced-fact thresholds (thresh.py, thresh2.py), as n >= threshold in every good colouring of [1, n]:
    chi(1) = chi(b^2) = chi(a b^2), chi(ab+1) != chi(1):  from n = N - ab      (all 17 / 7 pairs tested)
    chi(1) = chi(2):                                   from n = N - ab + 1
    chi(1) = chi(b^2) and [1, N] good: impossible   (so: Lemma A + Lemma B => upper bound)
- Minimal critical sets grow ~linearly in a (b=3: 49,61,68,82,88,106 for a=5,7,8,10,11,13; b=4: a=13:103, a=15:119),
  so NO fixed finite symbolic set certifies all a; closure.py (65k polynomials) stays SAT, as expected.
  => the proof needs an induction (chain) argument; this is plausibly why the upper bound is open.
- Critical sets live on: owners u (colours of b u, u up to ~3a plus a few large), the residue line r = b mod a
  (positions j with t = b + a j, mostly non-multiples of b up to ~1.5a-4a, plus a few near the top), and line r = 1.

## Next
- Line decomposition: f_r(j) = chi(r + a j); constraint f_r(j) = f_r(j+d) => f_r(j) != o(d), o(d) = chi(b d).
- Find an inductive invariant along line b (symbolic step lemma with an index k), then the endpoint contradiction.

## 2026-12-11 (later): results
### Lean-verified lower bound (all a, b) -- DONE
- ~/open-problem-hunt/radolean (Lean 4.36 + Mathlib), file Radolean/Lower.lean:
  `Rado.rado3_lower`: for coprime a > b >= 2 with b^2 + ab < a^2 + a + b, the colouring `col` of [1, N-1] is good.
  `Rado.rado3_lower_b2`: the b = 2 case (odd a >= 3), not covered by AZB Thm 1.3 (b >= 3).
  Axioms: propext, Classical.choice, Quot.sound only. Proof is 3 span arguments; the region condition is used once
  (b^2-multiples <= ab^2 vs the top block).
- b = 2: R3 = a^3 + a^2 + 5a + 1 checked for a = 7..13 (SAT N-1, UNSAT N); a = 3, 5 are larger (N is SAT there).

### Why the upper bound is hard
- Control experiment: in Chang-De Loera-Wesley's regime (b >= a+2, R3 = b^3) deletion-MUS sizes stay ~35-60 as a, b grow.
  In the AZB 1.1 regime they grow linearly in a (b=3: 49,61,68,82,88,106,126 for a=5..14), for every deletion order tried
  (top-down, bottom-up, middle-first, random). Same for b=2 (57..126 for a=7..15) and Conj 1.2 (26-33, 70-80, 117-121).
  => no fixed polynomial symbolic set (CDW Lemma 4.5 style) can work; a proof needs induction.
- AZB (2505.12085v3) prove NO upper bound symbolically; values only by SAT for a <= 30, b <= 15.
- 2-colour number R2 = a^2 + a + 1 (known in a(x-y)=bz literature, 1206.4885 / Yao 2013); the good 2-colouring of
  [1, M-1] is UNIQUE (c(1)=0): {b, 2b, ..., ab} vs the rest.

### Structure (all verified by SAT on many (a,b))
- psi(u) := chi(b u) is the extremal 2-colouring on [1, M-1] in every good colouring of [1, N-1]; colour 2 starts at u = M.
- D := first u where psi has used all 3 colours. g(D) = max n: for D >= ~M/2, g(D) = aD + 2ab exactly; smaller D: less.
  psi 3-coloured on [1, M-1] survives only up to n = N - a - 1 (with psi = 2 only at u = M-1).
- Line picture: t = r + a j; triples are (b d, two points of one line at distance d). Lines interact only via psi.
  Single line r (r != 0 mod b) with its own multiples tied to psi: max length D + 2b exactly (oneline2.py).
- KEY REDUCTION (line1test2.py): the sub-instance  b*[1, U]  ∪  {1, 1+a, ..., 1 + a(M+2b) = N}  is UNSAT exactly when
  U >= M, for all 11 pairs tested. So Conj 1.1 upper bound <=> the LINE LEMMA:
    psi: [1,M] -> 3 colours good;  f: [0, M+2b] -> 3 colours;  no f(i)=f(j)=psi(j-i) (j-i <= M);
    f(j1 + b m) = psi(u1 + a m)  (u1 = b^{-1} mod a, j1 = (b u1 - 1)/a)    =>  contradiction.
  (and with M+2b-1 instead it is satisfiable). All three ingredients are needed (reduced.py).
- Line Lemma MUS still grows (b=3: 80, 92, 100, 119 for a = 8,10,11,13): it uses psi on [1, ~ab], line positions
  [0, ~ab], and a few elements near both ends. Head facts are forced only for line length >= ~M (not local).

## PROOF STATUS (2026-12-11 evening)
Notation: M = a^2+a+1, psi(u) = chi(b u), lines t = r + a j. u1 = b^{-1} mod a in [1,a-1], j1 = (b u1 - 1)/a in [1,b-1].

LINE LEMMA (equivalent to the upper bound, by restriction to b*[1,M] ∪ {1 + a j : 0 <= j <= M+2b}):
  psi:[1,M]->3 good;  f:[0, M+2b]->3;  (P) no f(i)=f(j)=psi(j-i) for 1<=j-i<=M;  (I) f(j1+bm) = psi(u1+am)  => False.

Lemma U (2-colour uniqueness, PROVED by hand, a >= 4): a good 2-colouring of [1, a^2+a] has one class = {b,2b,...,ab}.
  Proof: lines {r + a j : 0<=j<=a} (length a+1), owners b d (d<=a). c := psi(b); p := min{d : psi(bd) != c}.
  c-positions are p-separated, c'-positions avoid distance p.
  p=2: words with no adjacent c and no c' at distance 2 have length <= 4 < a+1.
  3<=p<=a-2: window [0,p-1] has >= p-1 c'; their +p shifts (<= a) must be c but lie in a window of p -> <= 1 c;
     so min(p, a-p+1) <= 2. p=a: c only at line ends {0,a}, but b(a-1) is c at an interior position.
  p=a-1: every line has c exactly at {0,a}; b(a-2) is c at an interior position. So psi(bd)=c for d<=a, c-class has
  <= 1 element per line and contains b,...,ab (one per line).  (a=3,b=2: check by computer.)
  Corollary: psi on [1,M] uses 3 colours (M = 1 + a(a+1): if c1 then triple {b(a+1),1,M}; if c then {b(a+1-j1), b u1, M}).

CASE D = M (psi 2-coloured on [1,M-1]) -- PROVED by hand:
  By Lemma U psi = c0 on {b,..,ab}, c1 elsewhere on [1,M-1]; psi(M) = c2.
  Owner positions q_m = j1+bm have f = psi(u1+am) = c1 whenever b !| u1+am (one of any two consecutive m).
  Positions p in {0,b,2b,M,M+b,M+2b} are = 0 mod b, q_m != 0 mod b, so |p-q_m| (taken <= M-1, m in {0,1} or {2,3})
  is a non-multiple of b with psi = c1  => f(p) != c1.
  Pairs (i, i+M), i in {0,b,2b}: not both c2 (psi(M)=c2), no c1 => each has a c0. But c0 avoids distances b, 2b
  (psi = c0), so <= 1 c0 in {0,b,2b} and <= 1 in {M,M+b,M+2b}: 3 > 2. Contradiction.

REMAINING: CASE D < M (psi already 3-coloured on [1,M-1]).
  Data (reduced problem, a=8,b=3): max line positions = D+2b for D >= 39 (sometimes D+2b+2 near 36-38), <= 54 for D <= 35;
  target is to exclude M+2b+1 = 80. For D >= 38 the pigeonhole at distance D works: psi(b)=psi(2b)!=psi(1) and
  f != psi(1) at {0,b,2b,D,D+b} are forced (pigeon.py). Need: proofs of these for large D, and a crude bound for small D.

## 2026-12-11 late: D < M case, findings
- Pigeonhole at distance D, with roles c0 = psi(b), c2 = psi(D), c1 = the other colour, is forced down to D ~ 0.54M (pigeon2.py, a=10 b=3).
- Lemma S (proved): good 2-colouring of [1,K], lambda = floor((K-1)/a)+1 >= 5 => psi(bd) = psi(b) for d <= lambda-3, and each line has <= 2 elements of class C(b). So |C| <= 2a.
- Counting (no identification needed): A_c2 avoids distance D, A_c is sparse (gaps (w+1)b within each class mod b),
  A_c1 has <= |C|+1 per window of length D. This gives a contradiction for D in about [6a, M-5a] when a is large.
- noident.py: with NO identification the line is still <= D + ~2.5a for every D < M. Identification is needed only for D within ~2.5a of M.
- Small D (<= ~6a): line max ~2.6a-3.7a (smallD_b*.log). Mechanism (b=2 example): f is c2 on one parity class and c1 on the other,
  which forces phi = psi(b.) to be constant on [1, l/2], so l <= 2a+O(1). The general small-D argument is STILL OPEN.
- 2-colour classes of [1,K] (cclass2.py): C = b[1,w] plus extras that sit only on lines with no c-multiple.
- fullcheck.py (Line Lemma with symmetry breaking) solves in under 1s for a <= 16, so the exact value can be checked fast for large a (sweep in fullcheck_sweep.log).
PLAN: three regimes. Near M: sharp pigeonhole (Lemma S + owners). Middle: counting. Small D: new local argument. Small a: SAT.
- Convention: AZB values use NOT-necessarily-distinct solutions (distinct-only: (7,2) is SAT at N=428, contradicting their b=2 formula). Our Good includes x=y; reduced instances for (4,3),(7,2),(9,4),(16,5) need x=y triples.

## 2026-12-11 night: paper draft, literature, small-D data
- Paper draft: rado/paper/rado3.tex (tectonic). Table auto-built from radolean/certify.log by paper/mktable.py.
  Theorem large (proved, all estimates written): a >= 84 => D < 9a (middle range 9a..M-9a counting; near range M-9a..M-1
  pigeonhole with owners, F <= 20 elements on <= 10 free lines). Inequalities checked exactly for 84 <= a <= 20000
  (failures only for a <= 83), analytic beyond.
- Literature (checked): Wesley PhD thesis (UC Davis 2023) + Chang-De Loera-Wesley (arXiv 2210.03262): symbolic polynomial
  sets prove R3(a'(x-y)=b'z)=a'^3 for a' >= b'+2. Our equation is a'=b < b'=a: NOT covered. Their method needs bounded MUS;
  ours grow linearly. R2 formula for a(x-y)=bz: Burr-Loo (unpublished), proof in Landman-Robertson 2nd ed. 2014.
  arXiv 2611.01714 (Khamseh-Safareh, Nov 2026): 33-polynomial proof for x+(k-1)y=z; different equation.
  => no prior proof of AZB Conj 1.1 upper bound.
- Small D (< 9a) is the only open case for a >= 84. Data:
  * localD.py (psi on [1,T] only, f on [0,T], NO identification): max positions for a=20,b=3:
    D=3: 51 (2.55a), 5: 49, 7: 49, 10: 46 (2.3a), 20: 63 (3.15a), 30: 76, 40: 86 (4.3a). So obstruction is local, ~D+2.3a.
  * Dmus with line [0, D+2b] is SAT for small D (D=3..100 at a=20); with line [0,60]: MUS 68-74 elements at a=20
    (grows with a) -> no fixed symbolic set for small D either.
  * Extremal local witnesses (showlocal.py): D=3: f = parity type (two colours alternate, psi has no even numbers in
    their classes up to ~2a, third colour takes almost all distances; dies because 2b in the dominant class makes it
    2a-free). D=20: interval type.
- Idea list for small D (none finished): capacity lemma sum_k alpha(Delta_k, s) < s for windows s ~ Ca when all 3
  colours appear by D; multi-scale argument (dominant psi-class containing b*w is a*w-free, forcing even distances
  into the f-free classes at scale ~2a).
- Certificates: verified LRATs gzipped (radolean/compress_certs.sh); gunzip -k one to re-check its module.
- Queue (rado/queue3.sh): certify a=41..50 (stops if < 6 GB free), then SAT fullcheck a=51..55.
- NEW (late night): sum-set/product bound. In a window I of s <= D positions, X = A_c' ∩ I and Y = A_c ∩ I have
  nonzero differences of psi-colour c resp. c', so (x,y) -> x+y is injective: |X||Y| <= 2s-1 (no goodness needed).
  With it: Theorem large becomes a >= 36 => D < 6a (closed form for a >= 84: middle [6a, M-9a] by cases |X|<=4 / >=5;
  exact check thresh2.py gives D < 4.5a for 36 <= a <= 120; 4.25a fails at a=43). Open case is now D < 6a (4.5a).
- identD.py: WITH identification the max line for small D is ~D + 1.5a (a=20,b=3: D=3:49, 7:48, 10:29, 20:45, 40:70,
  80:116), so the near-M pigeonhole (which needs only D+2b) does not extend; small D needs a new idea.
- localcheck.py (psi uses 3 colours below 9a, T=12a, no identification) is UNSAT but SLOWER than the full reduced
  instance (a=40: 20-40 s vs 2-10 s), so full fullcheck.py stays the cheapest per-pair verification.
- CLIQUE LEMMA (proved, general, no Lemma S): if X lies in a window of length s and all positive differences of X lie
  in ONE colour class G of a good psi, then |X|(|X|-1) <= (s-1)(a+b). Proof: take the residue class mod b with most
  elements of X, indices i_1<...<i_k; b(i_l-i_j) in G => G is a(i_l-i_j)-free => translates D(X)+a*i_j pairwise
  disjoint inside an interval of s-1+a(i_k-i_1) <= (s-1)(1+a/b) integers; |D(X)| >= |X|-1, k >= |X|/b.
  With the product bound it alone gives a contradiction for 4(a+b)+21 <= D <= M-4a-2b-20 (all a, b).
  Combined exact bounds (thresh3.py): every D >= ~4.1-4.3a covered (a=40: 4.28a, 100: 4.11a). Barrier ~4a comes
  from |C| <= 2a (true window bound g(D) ~ a + D/a + 3, so the truth is ~3a). Below that, windows of length <= D are
  useless and the argument needs 3-coloured distances.
- THEOREM NOW: a >= 36 => D < 4.5a. Exact check thresh2fast.py (conservative O(1) bound on g) for 36 <= a <= 200,
  closed form for a >= 84: [4.5a,6a) via beta <= s/q + b, x* < 2q, g <= max(2q + s/q + b, 2a+1+(2s-1)/(2a+1));
  [6a, M-9a]; (M-9a, M) near pigeonhole. 4.25a fails (a=43). Open case = D < 4.5a. (thresh2fast 201..500 running.)
- LOCAL LEMMA CONJECTURE (stated in paper): local instance (no identification) has T+1 <= D + 2a + max(8, b+2).
  conjcheck_m.py: 0 violations over ALL admissible pairs 7<=a<=24, all 3<=D<4.5a (6944 cases).
  With constant 8 alone: 36 violations, all D ~ b (e.g. (11,7,8): D+2a+9; (20,13,15): D+2a+14).
  Tight: D+2a+8 at D=3 (a=20,25,31); D+2a+b+2 at (11,7,8). Lemma S (a),(b) SAT-verified a<=13 (checkS.py).
  Proving this conjecture (any linear bound for D<4.5a) + Thm large + Lean values => full AZB Conj 1.1 (+ b=2).
- 2026-12-12 03:02: queue3 done. Lean VERIFIED all 449 admissible pairs 4<=a<=50 (excl (5,2)); fullcheck UNSAT all 100 pairs a=51..55.
  Paper updated (Small D now stated for a>=51; amaxverified=50; 9 pages). queue4.sh: Lean a=51..55 running.
- conjcheck_m a=25..30: 0 violations (6970 cases). Total 13914 cases, 7<=a<=30. Paper updated.
- SIDE TRACK (rado2/): AZB Conj 1.2, R3(ax+ay=bz)=a^3 b (a odd, a<b<2a, coprime). Lower bound found (valuation layers +
  residue split + threshold on a^2 layer) BUT Zhiyuan Wu proved it first: Zenodo 10.5281/zenodo.25017771 (Dec 9 2026). Not new.
  Upper bound open. Reduction: restrict to aZ ∪ bZ (all UNSAT, <1s for a<=7). Triples there: (bu,bu',a(u+u')) and scaled.

## NEW RESULT 2026-12-12 ~04:20: even a for a(x+y)=bz (rado2/)
- THEOREM (Lean-verified, Radolean/EvenLift.lean, axioms propext/choice/Quot.sound only): a = 2^e a', a' odd,
  gcd(a,b)=1, d good 2-colouring of [1,M-1]  =>  lift a' e d good 3-colouring of [1, 2^e a'^2 M - 1].
  So R3 >= 2^e a'^2 R2. On a<b<2a (R2=ab, Harborth-Maasberg; checked a<=16) => R3 >= a^3 b / 2^e.
  Explains AZB Obs 2.3 (a^3b/2 for a=6,10,14; a^3b/4 for a=12). e=0 is Wu's lifting (Zenodo 25017771).
  Colouring: a'∤x residue split; v_{a'}(x)=1 -> R; x=a'^2 m: R if 2^e∤m else d(m/2^e). R never a z (z=aw, 2^e|z).
- Upper bounds via restriction to aZ ∪ bZ (any UNSAT subset proves R3<=N). AZB (15,29): 58.8h -> 85s.
- NEW exact values: R3(20,21)=42000, R3(20,23)=46000 (UB: evenub.py UNSAT; LB: lifted colouring brute-force GOOD).
- Conjecture: R3 = a^3 b / 2^{v2(a)} for a not a power of 2, a<b<2a coprime (e=0 is AZB Conj 1.2).
- Powers of 2: a=4: 180, 308 (=ab(a+b)); a=8: 1224, 1672, 1456(!), 2760; a=16,b=17: 8192.

## 2026-12-12 ~06:00: second lifting (residues mod a+b) + Lean exact values
- THEOREM (Lean: Radolean/ResLift.lean rlift_good, std axioms): gcd(a,b)=1, q | a+b, 3∤q, d good 2-col of [1,M-1]
  => thirds-of-residues colouring (multiples of q coloured 2*d(x/q)) is good on [1, qM-1]. So R3 >= q R2.
  Key fact: x+y+z ≡ 0 mod (a+b) for every solution.
- Powers of 2: a=2^k, a<b<2a, 3∤(a+b) => R3 >= ab(a+b). Exact in all cases computed: (4,7),(8,9),(8,11),(8,15),(16,19),(16,21)
  [16,21 PREDICTED 12432 before evenR3 confirmed]. CONJECTURE R3 = ab(a+b) there.
- 3|(a+b): (4,5)=180, (8,13)=1456=ab*2(a+b)/3, (16,17)=8192, (16,23)=9568=ab*2(a+b)/3. Not periodic mod 2(a+b)/3 (qsearch2.py).
- CDW tables (arXiv 2210.03262 Table 2 + 9): 53 finite coprime values; max(lift, residue) exact in 26 (22 lift incl. b<a, 4 residue: (2,5),(4,7),(4,9),(8,9)).
- a=24: R3 = a^3b/8 UB (aZ∪bZ UNSAT) for all 8 b; LB by lift (R2=ab to confirm).
- Lean exact-value certificates: radolean/certsum.py (lift) + certres.py (residue) -> Radolean/CertsSum/S_a_b.lean, log certsum.log.
- Paper: rado2/paper/evenrado.tex (6pp, "Two lifting bounds ...").

## 2026-12-12 ~06:30: third lifting (two-level, 3 | a+b) + finiteness conjecture
- THEOREM C (Lean: Radolean/ClassLift.lean clift_good, std axioms): 3q | a+b, 3∤q, gcd(a,b)=1 => R3 >= q*T,
  T = min_j R2^{(j)} (2-colour number inside class j mod 3). Non-multiples of q: colour (2(x mod q) - x - 1) mod 3;
  x = qk: palette avoids sigma(k mod 3) = q(1-k)-1 mod 3. Found by reading the SAT colouring of (8,13) forced periodic mod 21.
  Exact: R3(8,13) = 7*208 = 1456 (Lean-verified via CNFSum3 aZ∪bZ∪7Z), R3(16,23) = 13*736 = 9568. T = 2ab in both.
- (4,5)=180, (16,17)=8192 (b=a+1, 3|2a+1): no lift fits; not periodic (periodic.py, v2hyp.py). Open.
- HM99 Theorem 1 (read from scan): R2 = ab for b>=4, b/2<a<b; ceil(b/2) b for b/4<a<b/2; b(b+1)/2 for a<=b/4;
  ceil(a^2/b) a for b<a; (2,3)=10.
- Finiteness: CDW Lemma 3.1 (geometric) gives R3=inf if b>=4a or a>=2b. CDW tables: every coprime pair with b/4<a<2b finite.
  CONJECTURE: R3 finite iff b/4<a<2b. Probe (6,23) (b=4a-1): SAT on full [1,17500] (lift bound 4968); 20000 running.
- R3(16,25) = 16400 = ab(a+b) confirmed (2nd prediction). a=18: R3 = a^3b/2 for all 6 b (UB aZ∪bZ, R2=ab checked).
- 2026-12-12 ~07:15: R3(6,23) FINITE: full [1,20000] UNSAT (8.7M triples, 55 min), [1,17500] SAT. So 17501 <= R3(6,23) <= 20000.
  Supports finiteness conjecture at b = 4a-1 beyond the CDW tables.
- 2026-12-12 09:15 THEOREM D (new): 3q | a+b, 3 | q, q odd => R3 >= qT. Colour non-multiples x of q by (rho + X + 1 - [2rho > q]) mod 3,
  rho = x mod q, X = x div q; x = qk gets a colour != k mod 3 via a class-good d. Found by periodic2.py (period 45, free multiples
  of 15) on (16,29) at N=13919 (SAT in 2 s). Lean: radolean/Radolean/DLift.lean dlift_good, standard axioms only.
  R3(16,29) = 13920 = (2/3)ab(a+b), Lean-verified (certD.py, UB on 16Z∪29Z∪5Z). (32,49): T = 2ab = 3136 -> R3 >= 84672, UB test running.
  Also fixed: certres.py now falls back to aZ∪bZ∪qZ; R3(8,9)=1224, (16,25), (16,27), (16,31) Lean-verified.
- 2026-12-12 09:30 PREDICTIONS CONFIRMED at a=32: R3(32,49) = 84672 = (2/3)ab(a+b) (LB Thm D q=27, T=2ab=3136, d checked directly;
  UB CaDiCaL UNSAT on 32Z∪49Z∪9Z, 829 s, no LRAT check). R3(32,33) = 68640 = ab(a+b) (UB UNSAT on aZ∪bZ, LRAT 3.2 GB -> no Lean).
  (32,37): periodic structures (L,Q) in {(69,23),(138,23),(207,23),(69,69),(207,69)} all UNSAT at 54464 (consistent with conj (b)).
  CDW comparison with all four bounds: still 26/53 exact, C/D never best there, no bound exceeds a table value (cmpall.log).
  Element-MUS of restricted UB instances are large ((4,7): 46/110, (8,9): 130/328) and contain ~all multiples of ab -> no short proof.
  2-adic colourings (v2(x), odd(x) mod m), m<=32, all UNSAT for (4,3) N=383, (8,7) N=1535, (8,5) N=3071.
- 2026-12-12 09:45 k-COLOUR RESIDUE LIFTING: multiples of q never get colour 1 in rlift, so R_k >= q R_{k-1} (q | a+b, 3 ∤ q).
  Lean: radolean/Radolean/ResLiftK.lean rliftk_good (std axioms). R4(4,7) >= 3388, R4(8,11) >= 31768 (colourings checked). Paper Remark rem:k.
  (32,37) stronger UB restrictions running: rado2/ub3237.log.
- 2026-12-12 10:00 T = 2ab attempts: class-good colourings up to 2ab-1 are not interval blocks (<=3 changes) for (8,13),(16,23),(16,29);
  they can be taken periodic mod ab (not mod a, b, 2a, 3a, 3b, a+b, 2(a+b), 3(a+b)), but no single period-ab colouring is also
  good for the full equation on [1,ab-1]. No general proof of T >= 2ab yet.
## 2026-12-12 ~10:30: attack on the small-D local lemma
- W=2 REDUCTION (data): the local lemma bound is unchanged if psi only has to avoid the (E)-triples with w<=2,
  i.e. (G1) class of b is a-free and (G2) class of 2b is 2a-free (localW.py; a=13,16,20, b=3..7, D=3..60: W=2 max equals full max,
  always <= D+2a+max(8,b+2)). W=1 alone is unbounded (cap 12a) for some D (e.g. a=16 b=3 D=3, 40).
- Necessary f-only conditions: Delta_k = differences of A_k; Delta_0 ∩ Delta_1 ∩ Delta_2 = ∅; Gamma_c = Delta_{c+1} ∩ Delta_{c+2} ⊆ B_c,
  so Gamma_{psi(b)} ∪ {b} must be a-free and Gamma_{psi(2b)} ∪ {2b} must be 2a-free.
- Periodic f uses <= 2 colours (else multiples of the period are in all three Delta's); parity (period 2) f forces psi(even) = psi(2) = psi(2b)
  -> 2a-free class contains 2 and 2a+2 -> dies at ~2a. Interval type (D>=a): class of b = [1,a] (max a-free interval).
- W=2 MUS for D=3 grows linearly (a=10,13,16,19: 29/34/39/44 f-positions, 22/26/31/35 psi-distances) -> needs an inductive argument.
- Locality test (localX.py, a=16 b=3): restricting the f pair rule to distances <= D+2a still allows the cap for D=3,10 -> long distances needed.
- Status: no general proof yet. Promising: classify f by local periodic structure + forcing via Gamma sets.
- Forbidding 2-periodic f-windows (localNoPer.py, a=16 b=3): lam=4 -> D=3: 19 (vs 43), D=10: 37 (vs 38), D=20: 40 (vs 58), D=40: 51 (vs 78).
  So parity/constant stretches drive D=3 and large D; D~10 has a THIRD type: f = blocks "000222" (period 6) with rare 1s,
  psi = 1 on almost all of [1,2a] (class of 2b=6, 2a-free) -> dies just after 2a.
- Mechanism in the "f essentially 2-coloured" regime (A_z tiny, B_z dominant): if z in {psi(b), psi(2b)} then B_z is a- or 2a-free,
  so it cannot dominate past ~2a. If z not in {psi(b), psi(2b)}: b, 2b must avoid Gamma_z = Delta_x ∩ Delta_y; for block-alternating
  f with block length d, Gamma_z = everything except odd multiples of d, and b, 2b cannot both be odd multiples of d. Contradiction.
  Candidate proof plan: (1) dominant-class lemma (some B_z covers most of [1, ~2a] and A_z is sparse), (2) structure of 2-colourings
  with each class avoiding a small difference (block/parity), (3) the b/2b argument above + a-free/2a-free tails.
- 10:40 D=3 PROOF SKETCH (concept): Lemma A (finite, a-independent): with D=3, any f on 23 positions contains a 2-periodic
  window of length 8 (localNoPer lam=8 max = 22 for a=16,20,24 and b=3,5,7; at T<a no (G) constraint applies, so this is a pure
  check). The alternation must be in the two colours != psi(2) (it realizes 2,4,6 in both classes), so psi(even<=len) = psi(2);
  if 2b <= len then psi(2b) = psi(2) and the 2a-free class bounds each alternating stretch by ~2a+3. Remaining: gaps/phase shifts
  between stretches (same phase -> more even distances forced; shifted -> odd distances forced too).
- For D=10 the no-2-periodic bound GROWS with a (a=16,20,24,28: 38,46,55,62): the period-6 block type spans ~2a.
  So general D needs a structure lemma: long configurations contain a long 2-colour periodic stretch (period <= ~2D).
- PERIODIC STRETCH LEMMA (sketch, general): if f on a stretch longer than max(D, 2a)+p is periodic mod p with two colours
  R_x ⊔ R_y = Z/p, then Gamma_z ⊇ ((R_x-R_x) ∩ (R_y-R_y)) + pZ ∋ multiples of p. z in {psi(b),psi(2b)} -> a-/2a-free violation;
  else b, 2b avoid Gamma_z mod p; each R_k must also avoid some difference <= D mod p (psi uses all colours by D).
  Checked by hand for blocks (b and 2b cannot both be = p/2 mod p) and for p=3, R_x={0}; needs a full classification.
- STATUS: three components identified (structure lemma [open, the crux], periodic-stretch lemma [sketched], D=3 base [finite]).

## 2026-12-12 ~11:30: TWO-COLOUR STRETCH LEMMA (Lemma B), PROVED
Setting: local instance; psi two-coloured {0,1} on [1,D-1] (both used), psi(D)=2; (P); (G1) class of b a-free; (G2) class of 2b 2a-free.
Lemma B. If f uses at most two colours on a window [t,t+h], then h < max(3D-2, 2D+2a+2) (and h < D if only one colour).
Proof. One colour on the window: every delta<=h is realized, but min B_x <= D, so h < D.
Two colours x,y (z absent). Let dx = min B_x, dy = min B_y (one of them is D, the other < D), P = dx+dy <= 2D-1.
 (1) delta in B_x: f(j)=x => f(j+delta)=y (2 colours). So f(j)=x => f(j+dx)=y => f(j+P)=x and symmetrically: f is P-periodic on the window.
 (2) Assume h >= 3D-2 (so j+dx, j+dy fit for j<P). Residues R_x, R_y partition Z/P; R_x+dx ⊆ R_y, R_y+dy ⊆ R_x
     => R_y = R_x+dx, |R_x|=|R_y|=P/2; complements give R_x = R_x+2dx. Let g = period of R_x (stabiliser gZ/P): f is g-periodic on the window,
     dx ≡ g/2 (mod g), and R_x+t ⊆ R_y iff t ≡ g/2 (mod g). Write Q = g (even).
 (3) Hence for delta <= h-P: delta ≢ Q/2 (mod Q) => delta in Delta_x ∩ Delta_y => psi(delta) = z; and delta in B_x ∪ B_y => delta ≡ Q/2 (mod Q).
 (4) z != 2: delta=2 (Q=2) or delta=1 (Q>=4) is ≢ Q/2, < D (D>=3), so psi(delta)=z is one of the colours below D.
 (5) (G2) kills z = psi(2b): among delta in {1,2,3} one has delta, delta+2a both ≢ Q/2 (Q=2: delta=2; Q>=4: only 2 residues excluded),
     so B_z is not 2a-free once h-P >= 2a+3. So psi(2b) != z and, if 2b <= h-P, 2b ≡ Q/2 (mod Q).
     Q=2: 2b odd, impossible. Q>=4: same argument with a gives psi(b) != z, so b ≡ Q/2 and 2b ≡ 0 ≢ Q/2: impossible.
 So h >= max(3D-2, P+2a+3) is contradictory (2b < 2a). QED.
 Numerics (lemB.py, a=13,16,20, D=3..60): true max 2-coloured length is ~D+2a, always below the bound.
 Note (1)-(4) use no (G): any 2-coloured window of length >= 3D forces the global psi structure
 B_z ⊇ {delta <= h-P : delta ≢ Q/2 mod Q}, B_x ∪ B_y ⊆ Q/2+QZ on [1,h-P], z in {0,1}; and then A_z has pairwise differences ≡ Q/2,
 so at most 2 elements of A_z in any window of h-P+1 positions.

## GLOBAL PRODUCT LEMMA (proved): for D-windows W, W', |A_0 ∩ W| * |A_1 ∩ W'| <= 2D-1.
 (differences < D have psi in {0,1}, so Delta_0 and Delta_1 are disjoint below D everywhere; translate and use distinct sums.)
 With |A_2 ∩ any 2D-window| <= D (A_2 avoids D): max_W|A_0∩W| + max_W|A_1∩W| >= D/2, so for D >= 49 one colour r in {0,1}
 has at most 4 elements in every D-window.

## REDUCTION. Lemma A (needed): if every window of h >= 3D positions contains all three colours then n <= K h.
 Data (exp2.py, no (G), D=3..20, h=6..30): max n ≈ 3h-3, extremal = 2-coloured background + exactly 2 points of the third colour.
 (Pure version without D-structure is quadratic, h(h-1): the D-structure is essential.)
 Lemma A with K=3 + Lemma B => T+1 <= 3*max(3D, 2D+2a+3) <= 40.5a+O(1) < L for a >= 41 => Conjecture 1.1 for all a (given Lean a<=59).
 OPEN: prove Lemma A (any K < a/14 suffices for a >= 61).

## 2026-12-12 ~12:30: REDUCTION TO A D-ONLY "RIGIDITY LEMMA"
RIGIDITY LEMMA (conjectured; no a, no b, no (G)). Let D >= 3, f:[0,T]->{0,1,2}, psi:[1,T]->{0,1,2} with psi([1,D-1]) = {0,1}, psi(D) = 2,
and no i<j with f(i)=f(j)=psi(j-i). Then some colour occurs at most twice in [D, T-D].
 Evidence (struct/rigid2.py, rigid3.py, exp7.py): UNSAT for "every colour >= 3 times in [D,T-D]" for D=3..15 and T up to 14D+20,
 for D=20,30,40 with short middles, and with the three points of each colour forced >= 25 apart (D=6, T=100).
 Margin D is needed: with margin D/2 there are counterexamples (end effects), e.g. D=5 margin 2.
 Without the D-structure it is false (pure version: all colours dense, Sidon-like sparse classes).
PROOF OF CONJECTURE 1.1 FROM RIGIDITY (a >= 49): suppose small D (< 4.5a) and f on [0,L]. Lemma B ((G) w<=2): every window of beta+1
 positions, beta = max(3D-2, 2D+2a+2), contains all three colours. [D, L-D] contains >= 3 disjoint such windows when a >= 49
 (cases D >= 2a+4: needs a^2+a+5+2b >= 11D, ok as D < 4.5a and a >= 49; D <= 2a+3: needs a^2-21a-31 >= 0, ok for a >= 23).
 So every colour has >= 3 points in [D, L-D], contradicting Rigidity. With Lean (a <= 59) and Theorem large (a >= 36): all a.
MECHANISM DATA: short-middle cores (rigmus.py, D=20/30, middle 13 positions) use only the middle block, a few positions left of it,
 the block shifted by +D, distances 1..w and D-w..D+w. For D > 2(w+m) the restricted instance is independent of D (finite model),
 so LOCAL rigidity at a fixed window size is a finite computation for all D. GLOBAL rigidity (points far apart) needs the periodic
 background: once a z-free window of >= 3D exists, B_z ⊇ {delta ≢ Q/2 mod Q} (Lemma B (1)-(4), no (G)) and z-points within that range
 differ by ≡ Q/2, so no three of them (sum of two ≡ Q/2 is ≡ 0). Samples (exp5.py) show the background stays phase-aligned across z-points.
OPEN: prove Rigidity. Plan: (i) product lemma => one of colours 0,1 light; (ii) P-periodicity of the s/2 background away from r-points
 (each r-point blocks <= 4 indices i of f(i+P)=f(i)); (iii) exceptional differences E = complement of (R_s-R_s)∩(R_2-R_2) is sum-free.
- 13:00 rigscan.py (margin D, every T in [2D+8, 8D]): no counterexample for D=4..13 (D=14 running); D=3 has end-effect counterexamples
  with margin D (rare colour at 3,4 and T-4,T-3) but none with margin D+1 (T<=80). Paper statement uses [D+1, T-D-1].
- rado3.tex: new Section "A reduction to a rigidity statement": Lemma stretch (= Lemma B, full proof), Lemma product, Conjecture rigid,
  Proposition rigid (Rigidity => Conj 1.1 for a >= 49), evidence paragraph. 11 pages, 0 em dashes. Backup scratchpad/rado3.tex.bak2.
- PROOF PLAN FOR RIGIDITY:
  (I) sparse case (a z-free window of >= 3D-2 positions): structure (Q, R_x, anti-period Q/2). Across a z-point p the pattern can only
      change by flipping whole cosets of gcd(dx,P)Z/P (local rules are coset-wise), and a flipped coset gives an x-x pair at distance dx
      (or y-y at dy) straddling p unless those positions are z-points. So the phase is preserved; then Gamma_z covers non-Q/2 residues
      over the union and z-points pairwise ≡ Q/2 => <= 2 of them. Needs care when the next z-point is close.
  (II) dense case (every 3D-1 window has all colours): finite SAT per fixed D (monotone in n); for large D: product lemma => light colour r
      (<= 4 per D-window), f(i+P)=f(i) except near r-points, pure residue classes, exceptional set E nearly a coset => sum-free =>
      <= 2 r-points per window of length ~D^2/160. Constants poor: D0 large.

## 2026-12-12 ~14:30: SPARSE RIGIDITY THEOREM (proved) + remaining DENSE case
Setting as in Rigidity (no (G)). Structure from a 2-coloured window U (length h >= 3D-2): pi Q-periodic, pi(j+Q/2) = opposite,
dx ≡ dy ≡ Q/2 (mod Q), and psi(delta) = z for delta <= R := h-Q+1 with delta ≢ Q/2 (residues mod Q suffice, not mod P).
Z-RULE: two z-points at distance <= R differ by ≡ Q/2 (mod Q). So no three z-points within R.
DEFECT LEMMA (R >= 3D): V = maximal interval ⊇ U with f ∈ {pi, z}. Then V ⊇ [2D, T-2D].
 Proof: m = first defect right of V (f(m) = opposite of pi(m)), K = defects in [m,T]. (P) with dx in B_x, dy in B_y gives:
 for j in K, j ± d_j ∈ K ∪ Z (d_j = dy if pi(j)=x, dx if pi(j)=y), and positions < m in V give Z. Types alternate (d ≡ Q/2).
 With d_s < D: type-B start: z1=m-D; m+D ∈K; m+D-ds ∈Z (else m-ds∈Z, diff D-ds≡0); m+D+ds ∈K; m+ds ∈K; m+2ds ∈K;
 m+2ds-D gives a z at distance 2ds or 2D-2ds ≡ 0. Type-S start: z1=m-ds; m+ds ∈K; z2=m+ds-D; m+ds+D, m+D, m+2D, m+2D-ds,
 m+D-ds ∈ K; m+D-2ds gives z at distance D-ds or 3ds-D ≡ 0. Every branch: two z's at distance ≡ 0 (mod Q), <= 3D. QED.
SPARSE RIGIDITY: if f misses z on a window of >= 8D positions (so R >= 6D), then z occurs at most twice in [5D, T-5D].
 (3 z-points: some pair at distance delta* ≢ Q/2; if <= R Z-rule; else realise delta* as x-x and y-y pairs inside V near the pair,
 range of 6D+1 starting points has >= 3 candidates per residue, <= 2 blocked by z-points (one per residue per R-window).)
 sparsechk.py: no counterexample D=3..8 (window 5D, margin 3D, several T).
DENSE CASE VD(8D): every window of 8D positions contains all 3 colours => T <= c D. Monotone in T => one SAT call per D.
 vdchk.py: max T = 69, 31, 117, 140 for D = 3,4,5,6 (≈ 2.9 x 8D; extremal = pattern + 2 rare points just under 8D apart).
AZB: Lemma B + sparse rigidity + VD(8D) => small-D case for a >= ~110 (constants not optimised). Rigidity alone => a >= 49.

## 2026-12-12 ~11:55: PAUSED by Ari. State at pause
WINDOW LAW (new target, cleaner than rigidity): if every window of w positions has all 3 colours (D-structure only, no G) and w >= ~2D/3,
then T <= 3w-2. SAT: max T = 3w-3 or 3w-2 everywhere tested (vdw.py, vdlaw.py; logs struct/vdlaw_low.log, vdlaw_high.log).
Fails only for small w (about D/2 to 2D/3), irrelevant for AZB (we need w = beta+1 >= 3D-1).
Window law + Lemma B => small-D case for a >= 40 (M > 3*beta), better than rigidity route (a >= 49). Not yet proved for all D.
Distance cores (vdmus.py) use almost all distances up to ~w+D: no small local certificate.
Cert queues finished: queue_more2 stopped at disk 5G guard; (15,17),(15,19) LRAT too large; (16,21)/(32,37) NOT UNSAT as expected.
Resume: prove window law (light/heavy decomposition for large D + SAT for small D), then put it in rado3.tex.

## 2026-12-12 ~16:15: LIGHT LEMMA (new strongest target)
LL: D>=3, T>=4D, D-structure only (no G, no windows). Then one of colours 0,1 occurs at most twice in [4, T-4].
 SAT (llscan.py, lightint.py): margin 2 suffices for D=4..12, all T in [4D,10D] (step D/3); D=3 needs margin 4 (end pattern 22110).
 Fails for T=3D (interval type: 2-blocks ~D, h-blocks, 3 light points), so 4D is the right scale. Max min over whole [0,T] is 4 (2 at each end).
 LL => AZB small D for a>=40 (r light has <=2 pts in [4,M-4], every (beta+1)-window has r: need M >= 3 beta + 10).
 LL => rigidity for T>=4D. Window law now checked for all w in [3D-1,8D], D=3..14 (vdlaw2*.log).
 Cores (llmus.py) use almost all distances up to ~3.6D: no local certificate.
 Proof idea (large D): chains sigma(j)=j+d_h (f=h) or j+D (f=2) alternate h,2; sigma injective off r-points (collision => f=r);
 each r-point ends <=2 chains and starts <=2; ~P/2 chains, so background P-periodic on most residues even with several r-points.
LL THRESHOLD (llthresh.py): largest T with both 0,1 >=3 in [2,T-2] is exactly 3D+2 for D=6,8..14 (3D+3 for D=5,7; none for D=4; D=3 none with margin 4).
 Extremal unique up to symmetry: interval type, psi=r on [1,D-2], psi(D-1)=h, psi(D)=2; e.g. D=12: 222222222 0 22 11111111111 0 222222222222 0 11.
 So LL plausibly holds for T >= 3D+4 (paper states T >= 4D, notes the sharp threshold).
LL threshold T*=3D+2 also confirmed for D=18,20,24,28 (llbig.log): T=3D+1,3D+2 SAT; 3D+3..3D+6 UNSAT.
LOCAL LEMMA NEEDS ONLY G1+G2 (gmax.py): D-structure + no psi-mono (b,v,v+a) + no psi-mono (2b,v,v+2a) gives the SAME max T as full (G):
 (20,3): D=5,10,20,40 -> 48,45,62,85 both ways; (25,7): D=3,10,25,50,100 -> 60,52,77,105,157 (full G: 156). G1 alone or G2 alone: unbounded-ish
 (e.g. G1 only D=40: 241; G2 only D=10: >=180). So the small-D case = "Lemma B for 3-coloured f": D+G1+G2 => T <= D+2a+O(b).
LL proof notes: interval type (psi=r on [1,D-2]) has P=2D-1 odd so no long background; collision rule: f(t)=2, f(t+D-d_h)=h => f(t+D)=r.
 In AZB, G1 forces m = (length of initial constant run of psi)+1 <= a+1, so for D >= 2a+4 only m <= D/2 matters (D=12 data: T_max(m<=6) <= 27).

## 2026-12-12 ~17:30: SHARPER STRETCH BOUND (proved, in rado3.tex)
G1 => psi not constant on [1,a+1] => d_0,d_1 <= a+1. Lemma B only needs h >= P-1+max(d_x,d_y) and h >= P+2a+3, so for D >= 2a+4
every 2-coloured window has h < 2D+a (was 3D-2). New thresholds (thresholds computed exactly, all D < 4.5a):
 window law (now w >= 2D) => a >= 29; rigidity => a >= 38; light colour (<=2) => a >= 30;
 WEAK light colour (one of 0,1 occurs <= 5 times in [4,T-4]) => a >= 60, which with Lean a<=60 settles Conj 1.1 completely.
 (<=4 times => a>=50, <=6 times => a>=70.) Lean extension a=61..68 running (radolean/queue6.sh).
Repos (private, one per problem): rado-azb-conjecture, rado-sum-lifting, vdw-3ap-search, sidon-search. Build + push with python3 ~/open-problem-hunt/sync_repos.py "msg" (exports to ~/research-repos).

## 2026-12-12 ~17:40: LOCALITY (new)
* D-only window law: (P) only for u <= 2w already gives T <= 3w-2 (D<=10, w in {2D,3D}); with u <= ~2w-4 there are periodic
  configurations of every length (period ~2w: parity background + third colour every w-1). Scripts vdrange*.py, vdperiod.py.
  w >> D: window law holds for w up to 20D (D=3..8 so far, wlsweepA.log). Without the D-structure it is false (freelaw.py: T>=6w).
* Local LL: in the middle 2D of any config of length 3D, one of colours 0,1 has <= 2 points (locheavy.py, D=8,12,16).
* AZB (G1+G2) local lemma is SHORT-RANGE: (P) only for u <= max(D, 2a+2) suffices (azbrange2.py):
  (25,7,50):51 (25,7,25):52 (25,7,10):51 (25,7,100):100 (20,3,40):41 (20,3,10):41 (31,5,60):60 (31,5,20):33.
  With one less, configs 3x longer than Tmax exist (except D=10 cases). Grid running: azbgrid.log.
  => for D >= 2a+2 the local lemma only involves: A_2 avoids D; psi on [1,D-1] in {0,1}; G1/G2 on psi; distances < D.
* Extremal AZB (25,7,50) Tmax=105: 0 1^26 0 2^50 0 1^26 0 (block type, light colour = psi(b) = r).
* G1 consequence: F = Delta(A_c') ∩ Delta(A_c'') (c',c'' != psi(b)) is a-free. G2: same with 2a for psi(2b).
* Idea: density/Motzkin bound sum_c mu(B_c) < 1 => T = O(L/(1-sum mu)); for the extremal psi sum ~ 0.885.

## 2026-12-12 ~17:50: WINDOW METHOD for D >= n (new, partly proved)
For D >= n: colour 2 avoids D, so U = A_0 u A_1 meets every {x, x+D}. If Umax(n) <= (n-1)/2 (max |U| in a window of n positions;
psi on [1,n-1] two-coloured with G1,G2; no colour 2 constraint) then T <= D+n-2. Umax depends only on (a,b,n) (umax*.py).
Data: (20,3): Umax(n)=a+5=25 for n in [46,51]; least n0 = 2a+11 -> T <= D+2a+9 for D >= 2a+11 (local lemma says D+2a+7).
Sums trick: |A_H||A_L| <= 2n-1, so the light colour has <= 4 points (n ~ 2a..3a, a >= 28).
LEMMA W (proved): n <= 3a, Delta(S) a-free and 2a-free => |S| <= a+1 (two pairs at distance a or 2a give v, v+a or v, v+2a;
each class mod a has <= 3 points, pairwise a or 2a apart). => case psi(b)=psi(2b)=light colour done: |U| <= a+5.
Case psi(b)=psi(2b)=heavy: A_H avoids b and 2b => |A_H| <= (n+2b)/3 (chains mod b, no two at chain distance 1,2).
  With n=3a: (3a+2b)/3+4 <= (3a-1)/2 for a >= 52 (b < 0.618a).
Cases (psi(b),psi(2b)) = (light,heavy), (heavy,light): open. Goal: n = 3a => small-D case for 3a <= D < 4.5a.

## 2026-12-12 ~18:10: WINDOW LEMMA at n = 3a, case status (r = psi(1), heavy H, light L <= 4 points)
Need |A_H| <= 1.5a - 4.5 in every window of 3a positions (then T <= D+3a-2 whenever D >= 3a: small-D case done for 3a <= D < 4.5a).
* (psi(b),psi(2b)) = (L,L): Delta(A_H) a-free and 2a-free -> Lemma W: |A_H| <= a+1.  PROVED.
* (L,H): G1 (B_L a-free) + G2 (B_H 2a-free) => [a+1,2a-1] subset of B_H, so A_H has no distance in [a+1,2a-1]
  => A_H in [s0,s0+a] u [y0,3a-1] with y0-2a >= ... => |A_H| <= a+2.  PROVED.
* (H,H): A_H avoids b, 2b => chains mod b, no two at chain distance 1,2 => |A_H| <= (3a+2b)/3 <= 1.5a-4.5 for a >= 52. PROVED.
* (H,L): A_H avoids b, Delta(A_H) 2a-free (and [a+1,2a-1] in B_L). OPEN. Pure set max (hlpure.py): a=20: 21,21,22 (b=3,7,11);
  a=25: 28,28 (b=7,14). Pieces: span <= 2a => |S| <= a + (b-s+1)/2 or a+(s+1)/2 (chains mod b in 2a+1 positions);
  at most one pair at distance 2a; starts of a-pairs lie in an interval of length a; ends F + far part S_B: |F|+|S_B| <= g+2.
Optimal window (25,7,n=63, |U|=31) is case (H,L): A_h = blocks of b ones, period 2b, span < 2a, plus 4 r-points.
Umax(n) data (umax2.log): (20,3): a+5 on [46,51], n0=2a+11; (25,7): a+6 on [58,63], n0=2a+13.

## 2026-12-12 ~20:30: LEMMA P (the open piece of the window lemma)
LEMMA P (conj, clean): S subset Z, span sigma = 2a+t with 1 <= t <= a-1 (i.e. 2a < sigma < 3a), Delta(S) and Delta(S)+2a disjoint
  ==> |S| <= a+1.  No b needed. SAT: holds for all t, a=12,16,20 (nobspan.py), and hlspan (with b) shows max over sigma>2a is a+1.
  FAILS for sigma >= 3a (a=10: t=11 gives 12, grows ~N/2) and FAILS for odd modulus M (oddM.py: parity sets).  So a proof must use
  that 2a is EVEN: the self-complementary length a.  Lemma K form: two separated (or touching) pairs never have lengths summing to 2a;
  in particular all a-pairs pairwise overlap.  Column form: rows P0,P1,P2 (x = r*a + c), |S| = a + #two-point cols - #empty cols,
  two-point cols = a-pairs (2a-pairs impossible when sigma > 2a), so LEMMA P <=> #a-pairs <= #empty columns + 1.
  Proven bits: t=1,2 trivial; L0={0},L2={t} case (M t-free in (t,2a): mu_t <= a-1); exceptions "a in S" and "a+t in S" exclusive.
  For t < a/2: every type-12 column c<t has an EMPTY column c+a-t (its tau-predecessor); every type-01 column 1<=c<a-t has EMPTY c+t.
  But the naive map collides (colmap2.py): e.g. 01-col c, empty c+t, 12-col c+2t-a. Needs a Hall-type argument.
  Failed routes: single reflection x <-> c-x mod 2a (reflect.py: valid S with rho(c)>=2 for all odd c exist), rotation counts R(t)
  (N_{2a-t} can be ~t), t-chain excess (needs domain-wall counting), simple deletions (break validity).
  CONSEQUENCE (proved modulo Lemma P): window lemma at n = max(2a+b+10, 4b+27, 53) <= 3a, so NO good colouring with D >= n0,
  improving Theorem large (4.5a) to ~2a+b+10 (<= 2.62a+11).  Cases: LL a+1, LH a+2, HH (n+2b)/3, HL span<=2a mu_b(2a+1), span>2a P.

## 2026-12-12 ~21:30: LEMMA P, more reductions (no proof yet)
* EXACT REFORMULATION: with L0 = S∩[0,t), B = (S∩(2a,sigma]) - 2a, F = (B-L0)^+ (positive parts), the hypothesis
  Delta(S)∩(Delta(S)+2a) = ∅ is EQUIVALENT to: S is F-free, L0∩B = ∅, t,2a ∉ S. (Only the long pairs L0 x (B+2a) exceed 2a.)
* t-CHAIN IDENTITY (exact): |S| = (2a+1+|L0|+|B|-U)/2, U = #{p in [0,2a]: p,p+t ∉ S} ("defects").
  So LEMMA P <=> U >= |L0|+|B|-1.  Extremal sets: parity sets (evens below a wall, odds above), blocks of t with period 2t.
* GRAPH FORM: for each G ⊆ [1,t-1] (small forbidden), Phi = {2a,t} ∪ G ∪ (2a+H), H = [1,t-1]\G.  Residual graph R = [1,sigma-1]
  minus N(0) ∪ N(sigma): middle (t,2a) plus Lx = t-K, Rx = 2a+K, K = G∩(t-H), m = |K|.  LEMMA P <=> alpha(R) <= a-1.
  MATCHING CERTIFICATE (matchR.py): nu(R) >= |V(R)|-(a-1) for EVERY G, a = 8,11,13 (all t) and a=16 (t<=13). So a matching proves it.
  t-chains alone suffice iff #odd chains <= t-1-2m (always for t | a; fails e.g. t | 2a with 2a/t odd); greedy matchings fail.
* COLUMN/CYCLE FORM: along c -> c+t (mod a) every two-point column is flanked by weight <= 1 columns (t-free + Lemma K order).
  Claim Q (<= 1 "bad" segment 2,1,..,1,2) holds on all sampled near-max sets, but is FALSE in general (walkall.py a=12 t=8: two
  bad segments in different cycles, |S| = 10, compensated by empty cycles). Claim Q' (bad segment uses step 0->t) false too.
* Failed: single-step chains (chainodd2), hole deletion, double deletion (dbldel: fails sometimes), Cauchy-Davenport fold (cdcheck).
* Literature: nothing found on "Delta(S) avoids Delta(S)+m" (search 12/12).

## 2026-12-12 ~21:00: THREE-POINT (SWAP) LEMMA, covers 47 <= D < 4.5a for a >= 65 (to be written up)
Lemma. f:[0,T]->3 colours, psi:[1,T]->3 colours, no i<j with f(i)=f(j)=psi(j-i). Colour l, other two c,c' each avoid some distance <= d.
If A_l has p<q<r and n=|A_l|, then T-(r-p)+1 <= 3d + 9n.
Proof: d_i in Delta(A_l) so psi(d_i) != l; S(delta)=#{x: f(x)=f(x+delta)!=l} <= d + |A_l cap I1| + |A_l cap I2|
(map A_gamma cap I1 by +delta into A_gamma' cup A_l, and |A_gamma' cap I| <= (N+d)/2 by delta-chains).
Every x in [0,T-d3]: f(x),f(x+d1),f(x+d3) either hit l or two are equal (counted in S(d1),S(d2) at x+d1,S(d3)).
Application: T=M, d=D (A_2 avoids D, A_h avoids some u<D), l = light colour in {0,1}: n_l <= m_l*ceil((M+1)/D),
m_l from product lemma (m_l*m_h <= 2D-1, m_l+m_h >= D/2; m_l<=4 for D>=49, <=5 for D in [36,48]),
three consecutive l-points within 2beta+2 (lemma stretch), or within 2M/(n-2).
swapcover.py: for a in {65,...,400 sampled} every D in [47,4.5a) gives a contradiction. Full sweep a<=3000 was started then paused.
Checked on random SAT-valid configurations (swaptest2.py): S bound and triple bound always hold; triple bound sometimes tight.
Remaining after this: D <= 46 (a >= 65). Ideas: recurrence (three dense classes share a difference) + swap with sparsest colour.
Lean queue: a=64 complete (741 VERIFIED); paused at user request before a=65.

## 2026-12-12 late: three-point lemma WRITTEN UP (rado3.tex, Section "Three points of the light colour")
Theorem (thm:three): for every admissible pair with a >= 65, no good colouring has 47 <= D < 4.5a. Unconditional.
Proof = Lemma three points (S(delta) <= d+2n via pair counting e(k,k'), triple count) + light colour m_l <= mu(D) (<=5 for D>=36)
+ stretch lemma (3 consecutive light points within 2beta+2, or within 2M/(n-2)).
Coverage: analytic for a >= 788 (2(M+1) >= 47(33.5a+45)); exact check 65 <= a <= 800 by struct/swapsweep.py (0 failures; also a=60..64 fine).
Corollary: for a >= 65 a counterexample needs D <= 46. mu(45)=4, mu(46)=5 so D=45,46 fall to the same estimate for large a; D<=44 needs a new idea (9 mu(D) >= D).
Paper also updated: Lean values a <= 64 (741 pairs), Lemma P SAT-checked for a <= 37 (lemP_verify2.log).

## 2026-12-12 ~23:45: SMALL D CLOSED => CONJECTURE 1.1 PROVED (pending Lean certs for all 44 windows)
WINDOW LEMMA (finite, no (G)): for 3<=D<=46, (T0,m) = (44,4) D=3; (44,2) 4<=D<=13; (3D+4,2) 14<=D<=46:
  every (f,psi) on [0,T0] with (P), psi([1,D-1])={0,1}, psi(D)=2 has one of colours 0,1 at most twice in f([m,T0-m]).
  SAT: struct/winlight.py (core.py encoding, CaDiCaL) UNSAT for all D (winlight_3D4.log, winlight_T44.log); m=2 fails at D=3 (as known).
  Independent: struct/winlight_indep.py (fresh encoding, totalizer, Glucose4 + MiniSat22) agrees on spot checks; SAT models verified directly.
  Lean: radolean/Radolean/WinDef.lean (wcnf D T m), Window.lean (wcnf_sat soundness, window_of_unsat), certwin.py -> CertsWin/W_D.lean
  (theorem Rado.Win.window_D). D=10 VERIFIED (3.7MB LRAT, 60s).
THEOREM small (a >= 33): no good colouring with D <= 46. Proof: windows => one global light colour l (both-light or switching
  forces |A_2 cap J| > (|J|+D)/2), n <= 2 ceil((M+1-2m)/I0) + 2m, stretch lemma => 3 consecutive l-points within 2beta+2,
  three-point lemma: (M+1)(1-18/I0) <= 7D+4a+24+18m <= 4a+418, false for a >= 33 since I0 >= 37. (struct/smallD.py)
MAIN THEOREM: Conj 1.1 for all admissible pairs (b>=3), and b=2 for odd a>=7: Lean a<=64; a>=65 via DM, large, three, small.
Paper: rado3.tex new Section sec:small (lem:window, thm:small, thm:main). Also fixed slip in thm:large: "p<=a" -> "p<=a+1".
TODO: Lean-certify all 44 windows (certwin.py 3 46), cold re-read, restructure paper (title/abstract/intro, move conjectures to remarks).

## 2026-12-13 ~02:00: window lemma fully Lean-verified
- certwin.py 3 46: all 44 VERIFIED (largest LRAT D=45, 4.3 GB, sat 505 s, lean 347 s). Negative test: w_5.lrat against wcnf 4 44 2 is rejected by native_decide. #print axioms: propext, Classical.choice, Quot.sound + native_decide aux.
- ThreePoints.lean: Lemma 14 (three_points) in Lean, standard axioms only. Paper proof of S(delta) <= d+2n simplified to the X1/X2 version used in Lean.
- thresh2fast 201..600 at 4.5a: 0 failures (after the p <= a+1 fix).
- winlight_indep.py sweep (Glucose4 + MiniSat22, fresh encoding): log struct/indep_sweep.log.
- Zenodo draft (unpublished) 25131076, reserved DOI 10.5281/zenodo.25131076. Bright Gmail draft ready (send only after Zenodo is published).
- ~03:00: SmallD.lean (Theorem 18, inputs: window lemma + stretch gap) compiles, std axioms; SmallGlue4.lean composes the certified D=4 window theorem. Paper updated (16 pp). Stretch.lean (Lemma 12 in Lean, E/S coset proof) is WORK IN PROGRESS: 3 compile errors left (hmod rewrite at line ~197, hdxg branch goals); not imported anywhere. Zenodo draft still has the OLD zip/PDF (no SmallD); rebuild package + replace files before publishing.
- ~04:00: Stretch.lean done (Lemma 12 via exchanging-shift coset E = {δ ≡ Q/2 mod Q}; gap for D <= 2a+4); no_small_D_full = Theorem 18 from (P), (G), WindowStatement. indep_sweep: 88/88 UNSAT. Zenodo draft files replaced (md5 pdf bea0830e, zip 0c135897). Bright draft recreated with new PDF (r-706966893613326833).
- 2026-12-13: Zenodo 10.5281/zenodo.25131076 published by Ari; DOI resolves.
