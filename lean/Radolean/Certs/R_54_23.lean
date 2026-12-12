import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_54_23 : (rcnf 54 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_54_23.lrat") (by native_decide)

/-- `R₃(54x + 23y = 23z) = 162919`. -/
theorem rado3_54_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 54 23 162919 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 54 23 (162919 - 1) c) := by
  have hN : N3 54 23 = 162919 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 54 23 (by norm_num) (by norm_num) rcnf_unsat_54_23,
    rado3_lower 54 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
