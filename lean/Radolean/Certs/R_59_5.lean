import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_5 : (rcnf 59 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_5.lrat") (by native_decide)

/-- `R₃(59x + 5y = 5z) = 209510`. -/
theorem rado3_59_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 5 209510 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 5 (209510 - 1) c) := by
  have hN : N3 59 5 = 209510 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 5 (by norm_num) (by norm_num) rcnf_unsat_59_5,
    rado3_lower 59 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
