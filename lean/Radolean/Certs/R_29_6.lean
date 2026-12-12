import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_6 : (rcnf 29 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_6.lrat") (by native_decide)

/-- `R₃(29x + 6y = 6z) = 25608`. -/
theorem rado3_29_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 6 25608 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 6 (25608 - 1) c) := by
  have hN : N3 29 6 = 25608 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 6 (by norm_num) (by norm_num) rcnf_unsat_29_6,
    rado3_lower 29 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
