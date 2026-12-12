import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_9 : (rcnf 59 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_9.lrat") (by native_decide)

/-- `R₃(59x + 9y = 9z) = 209982`. -/
theorem rado3_59_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 9 209982 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 9 (209982 - 1) c) := by
  have hN : N3 59 9 = 209982 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 9 (by norm_num) (by norm_num) rcnf_unsat_59_9,
    rado3_lower 59 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
