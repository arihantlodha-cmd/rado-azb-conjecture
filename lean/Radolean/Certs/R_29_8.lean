import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_8 : (rcnf 29 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_8.lrat") (by native_decide)

/-- `R₃(29x + 8y = 8z) = 25724`. -/
theorem rado3_29_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 8 25724 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 8 (25724 - 1) c) := by
  have hN : N3 29 8 = 25724 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 8 (by norm_num) (by norm_num) rcnf_unsat_29_8,
    rado3_lower 29 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
