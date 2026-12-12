import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_27 : (rcnf 56 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_27.lrat") (by native_decide)

/-- `R₃(56x + 27y = 27z) = 181833`. -/
theorem rado3_56_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 27 181833 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 27 (181833 - 1) c) := by
  have hN : N3 56 27 = 181833 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 27 (by norm_num) (by norm_num) rcnf_unsat_56_27,
    rado3_lower 56 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
