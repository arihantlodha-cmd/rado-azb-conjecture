import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_11 : (rcnf 56 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_11.lrat") (by native_decide)

/-- `R₃(56x + 11y = 11z) = 180041`. -/
theorem rado3_56_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 11 180041 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 11 (180041 - 1) c) := by
  have hN : N3 56 11 = 180041 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 11 (by norm_num) (by norm_num) rcnf_unsat_56_11,
    rado3_lower 56 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
