import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_9 : (rcnf 29 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_9.lrat") (by native_decide)

/-- `R₃(29x + 9y = 9z) = 25782`. -/
theorem rado3_29_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 9 25782 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 9 (25782 - 1) c) := by
  have hN : N3 29 9 = 25782 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 9 (by norm_num) (by norm_num) rcnf_unsat_29_9,
    rado3_lower 29 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
