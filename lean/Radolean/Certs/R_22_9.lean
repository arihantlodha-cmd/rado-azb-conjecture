import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_22_9 : (rcnf 22 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_22_9.lrat") (by native_decide)

/-- `R₃(22x + 9y = 9z) = 11551`. -/
theorem rado3_22_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 22 9 11551 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 22 9 (11551 - 1) c) := by
  have hN : N3 22 9 = 11551 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 22 9 (by norm_num) (by norm_num) rcnf_unsat_22_9,
    rado3_lower 22 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
