import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_13_5 : (rcnf 13 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_13_5.lrat") (by native_decide)

/-- `R₃(13x + 5y = 5z) = 2510`. -/
theorem rado3_13_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 13 5 2510 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 13 5 (2510 - 1) c) := by
  have hN : N3 13 5 = 2510 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 13 5 (by norm_num) (by norm_num) rcnf_unsat_13_5,
    rado3_lower 13 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
