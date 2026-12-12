import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_29 : (rcnf 56 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_29.lrat") (by native_decide)

/-- `R₃(56x + 29y = 29z) = 182057`. -/
theorem rado3_56_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 29 182057 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 29 (182057 - 1) c) := by
  have hN : N3 56 29 = 182057 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 29 (by norm_num) (by norm_num) rcnf_unsat_56_29,
    rado3_lower 56 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
