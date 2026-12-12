import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_13 : (rcnf 70 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_13.lrat") (by native_decide)

/-- `R₃(70x + 13y = 13z) = 349791`. -/
theorem rado3_70_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 13 349791 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 13 (349791 - 1) c) := by
  have hN : N3 70 13 = 349791 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 13 (by norm_num) (by norm_num) rcnf_unsat_70_13,
    rado3_lower 70 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
