import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_17 : (rcnf 56 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_17.lrat") (by native_decide)

/-- `R₃(56x + 17y = 17z) = 180713`. -/
theorem rado3_56_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 17 180713 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 17 (180713 - 1) c) := by
  have hN : N3 56 17 = 180713 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 17 (by norm_num) (by norm_num) rcnf_unsat_56_17,
    rado3_lower 56 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
