import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_14_9 : (rcnf 14 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_14_9.lrat") (by native_decide)

/-- `R₃(14x + 9y = 9z) = 3207`. -/
theorem rado3_14_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 14 9 3207 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 14 9 (3207 - 1) c) := by
  have hN : N3 14 9 = 3207 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 14 9 (by norm_num) (by norm_num) rcnf_unsat_14_9,
    rado3_lower 14 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
