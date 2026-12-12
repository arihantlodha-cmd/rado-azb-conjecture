import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_5_3 : (rcnf 5 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_5_3.lrat") (by native_decide)

/-- `R₃(5x + 3y = 3z) = 186`. -/
theorem rado3_5_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 5 3 186 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 5 3 (186 - 1) c) := by
  have hN : N3 5 3 = 186 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 5 3 (by norm_num) (by norm_num) rcnf_unsat_5_3,
    rado3_lower 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
