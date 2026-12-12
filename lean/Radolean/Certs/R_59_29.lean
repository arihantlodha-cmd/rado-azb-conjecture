import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_29 : (rcnf 59 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_29.lrat") (by native_decide)

/-- `R₃(59x + 29y = 29z) = 212342`. -/
theorem rado3_59_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 29 212342 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 29 (212342 - 1) c) := by
  have hN : N3 59 29 = 212342 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 29 (by norm_num) (by norm_num) rcnf_unsat_59_29,
    rado3_lower 59 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
