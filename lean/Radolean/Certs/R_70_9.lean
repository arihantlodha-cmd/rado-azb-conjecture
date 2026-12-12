import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_9 : (rcnf 70 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_9.lrat") (by native_decide)

/-- `R₃(70x + 9y = 9z) = 349231`. -/
theorem rado3_70_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 9 349231 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 9 (349231 - 1) c) := by
  have hN : N3 70 9 = 349231 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 9 (by norm_num) (by norm_num) rcnf_unsat_70_9,
    rado3_lower 70 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
