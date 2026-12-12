import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_40_23 : (rcnf 40 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_40_23.lrat") (by native_decide)

/-- `R₃(40x + 23y = 23z) = 67481`. -/
theorem rado3_40_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 40 23 67481 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 40 23 (67481 - 1) c) := by
  have hN : N3 40 23 = 67481 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 40 23 (by norm_num) (by norm_num) rcnf_unsat_40_23,
    rado3_lower 40 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
