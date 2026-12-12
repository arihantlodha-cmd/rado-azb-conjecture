import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_25 : (rcnf 56 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_25.lrat") (by native_decide)

/-- `R₃(56x + 25y = 25z) = 181609`. -/
theorem rado3_56_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 25 181609 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 25 (181609 - 1) c) := by
  have hN : N3 56 25 = 181609 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 25 (by norm_num) (by norm_num) rcnf_unsat_56_25,
    rado3_lower 56 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
