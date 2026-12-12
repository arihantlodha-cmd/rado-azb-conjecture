import Radolean.CertsWin.W_4
import Radolean.SmallD
open Rado.Small
/-- The certified window theorem for `D = 4` is exactly the input `WindowStatement 4 44 2`. -/
theorem glue4 : WindowStatement 4 44 2 := fun F P hF hP hg hlt hD h0 h1 =>
  Rado.Win.window_4 F P hF hP hg hlt hD h0 h1
/-- Theorem 18 for `D = 4`, with only the stretch lemma as remaining input. -/
theorem small4 (a : ℕ) (f ψ : ℕ → Fin 3) (ha : 33 ≤ a)
    (hP : ∀ i j, i < j → j ≤ a ^ 2 + a + 1 → ¬ (f i = f j ∧ f j = ψ (j - i)))
    (hlt : ∀ u, 1 ≤ u → u < 4 → ψ u ≠ 2) (hψD : ψ 4 = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < 4 ∧ ψ u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < 4 ∧ ψ u = 1)
    (hgap : ∀ ℓ : Fin 3, ℓ ≠ 2 → ∀ t h, t + h ≤ a ^ 2 + a + 1 →
      (∀ j, t ≤ j → j ≤ t + h → f j ≠ ℓ) → h < 2 * 4 + 2 * a + 2) : False :=
  no_small_D a 4 44 2 f ψ ha (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hP hψD h0 h1
    (hW_of_window 4 44 2 _ glue4 f ψ hP hlt hψD h0 h1) hgap

