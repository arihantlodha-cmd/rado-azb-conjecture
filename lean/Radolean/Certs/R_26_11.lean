import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_26_11 : (rcnf 26 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_26_11.lrat") (by native_decide)

/-- `R₃(26x + 11y = 11z) = 18851`. -/
theorem rado3_26_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 26 11 18851 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 26 11 (18851 - 1) c) := by
  have hN : N3 26 11 = 18851 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 26 11 (by norm_num) (by norm_num) rcnf_unsat_26_11,
    rado3_lower 26 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
