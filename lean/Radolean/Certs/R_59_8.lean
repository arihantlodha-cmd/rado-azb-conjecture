import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_8 : (rcnf 59 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_8.lrat") (by native_decide)

/-- `R₃(59x + 8y = 8z) = 209864`. -/
theorem rado3_59_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 8 209864 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 8 (209864 - 1) c) := by
  have hN : N3 59 8 = 209864 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 8 (by norm_num) (by norm_num) rcnf_unsat_59_8,
    rado3_lower 59 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
