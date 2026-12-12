import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_46_11 : (rcnf 46 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_46_11.lrat") (by native_decide)

/-- `R₃(46x + 11y = 11z) = 100511`. -/
theorem rado3_46_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 46 11 100511 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 46 11 (100511 - 1) c) := by
  have hN : N3 46 11 = 100511 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 46 11 (by norm_num) (by norm_num) rcnf_unsat_46_11,
    rado3_lower 46 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
