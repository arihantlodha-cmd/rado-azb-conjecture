import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_54_11 : (rcnf 54 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_54_11.lrat") (by native_decide)

/-- `R₃(54x + 11y = 11z) = 161623`. -/
theorem rado3_54_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 54 11 161623 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 54 11 (161623 - 1) c) := by
  have hN : N3 54 11 = 161623 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 54 11 (by norm_num) (by norm_num) rcnf_unsat_54_11,
    rado3_lower 54 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
