import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_12 : (rcnf 41 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_12.lrat") (by native_decide)

/-- `R₃(41x + 12y = 12z) = 71628`. -/
theorem rado3_41_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 12 71628 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 12 (71628 - 1) c) := by
  have hN : N3 41 12 = 71628 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 12 (by norm_num) (by norm_num) rcnf_unsat_41_12,
    rado3_lower 41 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
