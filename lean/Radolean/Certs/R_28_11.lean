import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_28_11 : (rcnf 28 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_28_11.lrat") (by native_decide)

/-- `R₃(28x + 11y = 11z) = 23381`. -/
theorem rado3_28_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 28 11 23381 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 28 11 (23381 - 1) c) := by
  have hN : N3 28 11 = 23381 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 28 11 (by norm_num) (by norm_num) rcnf_unsat_28_11,
    rado3_lower 28 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
