import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_11 : (rcnf 61 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_11.lrat") (by native_decide)

/-- `R₃(61x + 11y = 11z) = 232106`. -/
theorem rado3_61_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 11 232106 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 11 (232106 - 1) c) := by
  have hN : N3 61 11 = 232106 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 11 (by norm_num) (by norm_num) rcnf_unsat_61_11,
    rado3_lower 61 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
