import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_3 : (rcnf 59 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_3.lrat") (by native_decide)

/-- `R₃(59x + 3y = 3z) = 209274`. -/
theorem rado3_59_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 3 209274 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 3 (209274 - 1) c) := by
  have hN : N3 59 3 = 209274 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 3 (by norm_num) (by norm_num) rcnf_unsat_59_3,
    rado3_lower 59 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
