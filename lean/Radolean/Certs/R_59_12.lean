import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_12 : (rcnf 59 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_12.lrat") (by native_decide)

/-- `R₃(59x + 12y = 12z) = 210336`. -/
theorem rado3_59_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 12 210336 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 12 (210336 - 1) c) := by
  have hN : N3 59 12 = 210336 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 12 (by norm_num) (by norm_num) rcnf_unsat_59_12,
    rado3_lower 59 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
