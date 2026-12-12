import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_3 : (rcnf 29 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_3.lrat") (by native_decide)

/-- `R₃(29x + 3y = 3z) = 25434`. -/
theorem rado3_29_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 3 25434 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 3 (25434 - 1) c) := by
  have hN : N3 29 3 = 25434 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 3 (by norm_num) (by norm_num) rcnf_unsat_29_3,
    rado3_lower 29 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
