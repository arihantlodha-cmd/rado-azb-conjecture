import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_30 : (rcnf 59 30).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_30.lrat") (by native_decide)

/-- `R₃(59x + 30y = 30z) = 212460`. -/
theorem rado3_59_30 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 30 212460 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 30 (212460 - 1) c) := by
  have hN : N3 59 30 = 212460 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 30 (by norm_num) (by norm_num) rcnf_unsat_59_30,
    rado3_lower 59 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
