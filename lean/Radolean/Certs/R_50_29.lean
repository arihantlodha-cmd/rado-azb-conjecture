import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_50_29 : (rcnf 50 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_50_29.lrat") (by native_decide)

/-- `R₃(50x + 29y = 29z) = 130451`. -/
theorem rado3_50_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 50 29 130451 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 50 29 (130451 - 1) c) := by
  have hN : N3 50 29 = 130451 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 50 29 (by norm_num) (by norm_num) rcnf_unsat_50_29,
    rado3_lower 50 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
