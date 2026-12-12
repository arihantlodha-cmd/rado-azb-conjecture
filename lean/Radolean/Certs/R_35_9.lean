import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_35_9 : (rcnf 35 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_35_9.lrat") (by native_decide)

/-- `R₃(35x + 9y = 9z) = 44766`. -/
theorem rado3_35_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 35 9 44766 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 35 9 (44766 - 1) c) := by
  have hN : N3 35 9 = 44766 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 35 9 (by norm_num) (by norm_num) rcnf_unsat_35_9,
    rado3_lower 35 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
