import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_5 : (rcnf 29 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_5.lrat") (by native_decide)

/-- `R₃(29x + 5y = 5z) = 25550`. -/
theorem rado3_29_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 5 25550 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 5 (25550 - 1) c) := by
  have hN : N3 29 5 = 25550 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 5 (by norm_num) (by norm_num) rcnf_unsat_29_5,
    rado3_lower 29 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
