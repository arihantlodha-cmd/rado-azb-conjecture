import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_12 : (rcnf 43 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_12.lrat") (by native_decide)

/-- `R₃(43x + 12y = 12z) = 82432`. -/
theorem rado3_43_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 12 82432 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 12 (82432 - 1) c) := by
  have hN : N3 43 12 = 82432 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 12 (by norm_num) (by norm_num) rcnf_unsat_43_12,
    rado3_lower 43 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
