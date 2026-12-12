import Radolean.CertsWin.W_4
import Radolean.Stretch

/-!
# Theorem 18 for `D = 4`, composed with the certified window lemma

`window_4` (from the LRAT certificate in `CertsWin/W_4.lean`) is exactly `WindowStatement 4 44 2`, so
Theorem 18 for `D = 4` follows from (P) and (G) alone. The other values of `D` are identical, with
`(T0, m) = (44, 4)` for `D = 3`, `(44, 2)` for `D ≤ 13` and `(3 D + 4, 2)` otherwise.
Building this file needs `certs_win/w_4.lrat`.
-/

open Rado.Small

theorem glue4 : WindowStatement 4 44 2 := fun F P hF hP hg hlt hD h0 h1 =>
  Rado.Win.window_4 F P hF hP hg hlt hD h0 h1

theorem small4 (a b : ℕ) (f ψ : ℕ → Fin 3) (ha : 33 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a)
    (hP : ∀ i j, i < j → j ≤ a ^ 2 + a + 1 → ¬ (f i = f j ∧ f j = ψ (j - i)))
    (hG : ∀ x y z, 1 ≤ x → 1 ≤ y → z ≤ a ^ 2 + a + 1 → a * x + b * y = b * z → ¬ (ψ x = ψ y ∧ ψ y = ψ z))
    (hlt : ∀ u, 1 ≤ u → u < 4 → ψ u ≠ 2) (hψD : ψ 4 = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < 4 ∧ ψ u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < 4 ∧ ψ u = 1) : False :=
  Rado.Stretch.no_small_D_full a b 4 44 2 f ψ ha hb hba (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) glue4 hP hG hlt hψD h0 h1
