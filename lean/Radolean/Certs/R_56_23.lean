import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_23 : (rcnf 56 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_23.lrat") (by native_decide)

/-- `R₃(56x + 23y = 23z) = 181385`. -/
theorem rado3_56_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 23 181385 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 23 (181385 - 1) c) := by
  have hN : N3 56 23 = 181385 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 23 (by norm_num) (by norm_num) rcnf_unsat_56_23,
    rado3_lower 56 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
