import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_29 : (rcnf 51 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_29.lrat") (by native_decide)

/-- `R₃(51x + 29y = 29z) = 138262`. -/
theorem rado3_51_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 29 138262 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 29 (138262 - 1) c) := by
  have hN : N3 51 29 = 138262 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 29 (by norm_num) (by norm_num) rcnf_unsat_51_29,
    rado3_lower 51 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
