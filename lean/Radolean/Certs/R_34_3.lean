import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_34_3 : (rcnf 34 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_34_3.lrat") (by native_decide)

/-- `R₃(34x + 3y = 3z) = 40699`. -/
theorem rado3_34_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 34 3 40699 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 34 3 (40699 - 1) c) := by
  have hN : N3 34 3 = 40699 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 34 3 (by norm_num) (by norm_num) rcnf_unsat_34_3,
    rado3_lower 34 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
