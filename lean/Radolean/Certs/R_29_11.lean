import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_11 : (rcnf 29 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_11.lrat") (by native_decide)

/-- `R₃(29x + 11y = 11z) = 25898`. -/
theorem rado3_29_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 11 25898 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 11 (25898 - 1) c) := by
  have hN : N3 29 11 = 25898 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 11 (by norm_num) (by norm_num) rcnf_unsat_29_11,
    rado3_lower 29 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
