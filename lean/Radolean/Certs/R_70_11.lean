import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_11 : (rcnf 70 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_11.lrat") (by native_decide)

/-- `R₃(70x + 11y = 11z) = 349511`. -/
theorem rado3_70_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 11 349511 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 11 (349511 - 1) c) := by
  have hN : N3 70 11 = 349511 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 11 (by norm_num) (by norm_num) rcnf_unsat_70_11,
    rado3_lower 70 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
