import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_12 : (rcnf 29 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_12.lrat") (by native_decide)

/-- `R₃(29x + 12y = 12z) = 25956`. -/
theorem rado3_29_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 12 25956 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 12 (25956 - 1) c) := by
  have hN : N3 29 12 = 25956 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 12 (by norm_num) (by norm_num) rcnf_unsat_29_12,
    rado3_lower 29 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
