import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_23 : (rcnf 41 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_23.lrat") (by native_decide)

/-- `R₃(41x + 23y = 23z) = 72530`. -/
theorem rado3_41_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 23 72530 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 23 (72530 - 1) c) := by
  have hN : N3 41 23 = 72530 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 23 (by norm_num) (by norm_num) rcnf_unsat_41_23,
    rado3_lower 41 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
