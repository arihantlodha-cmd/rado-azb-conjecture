import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_28_9 : (rcnf 28 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_28_9.lrat") (by native_decide)

/-- `R₃(28x + 9y = 9z) = 23269`. -/
theorem rado3_28_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 28 9 23269 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 28 9 (23269 - 1) c) := by
  have hN : N3 28 9 = 23269 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 28 9 (by norm_num) (by norm_num) rcnf_unsat_28_9,
    rado3_lower 28 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
