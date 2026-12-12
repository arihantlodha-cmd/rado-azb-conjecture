import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_10 : (rcnf 29 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_10.lrat") (by native_decide)

/-- `R₃(29x + 10y = 10z) = 25840`. -/
theorem rado3_29_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 10 25840 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 10 (25840 - 1) c) := by
  have hN : N3 29 10 = 25840 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 10 (by norm_num) (by norm_num) rcnf_unsat_29_10,
    rado3_lower 29 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
