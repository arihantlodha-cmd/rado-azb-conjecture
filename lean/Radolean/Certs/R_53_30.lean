import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_30 : (rcnf 53 30).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_30.lrat") (by native_decide)

/-- `R₃(53x + 30y = 30z) = 154920`. -/
theorem rado3_53_30 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 30 154920 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 30 (154920 - 1) c) := by
  have hN : N3 53 30 = 154920 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 30 (by norm_num) (by norm_num) rcnf_unsat_53_30,
    rado3_lower 53 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
