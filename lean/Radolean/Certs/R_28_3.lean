import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_28_3 : (rcnf 28 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_28_3.lrat") (by native_decide)

/-- `R₃(28x + 3y = 3z) = 22933`. -/
theorem rado3_28_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 28 3 22933 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 28 3 (22933 - 1) c) := by
  have hN : N3 28 3 = 22933 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 28 3 (by norm_num) (by norm_num) rcnf_unsat_28_3,
    rado3_lower 28 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
