import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_22_3 : (rcnf 22 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_22_3.lrat") (by native_decide)

/-- `R₃(22x + 3y = 3z) = 11287`. -/
theorem rado3_22_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 22 3 11287 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 22 3 (11287 - 1) c) := by
  have hN : N3 22 3 = 11287 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 22 3 (by norm_num) (by norm_num) rcnf_unsat_22_3,
    rado3_lower 22 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
