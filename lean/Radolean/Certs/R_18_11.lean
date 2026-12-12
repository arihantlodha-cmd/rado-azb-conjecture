import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_18_11 : (rcnf 18 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_18_11.lrat") (by native_decide)

/-- `R₃(18x + 11y = 11z) = 6571`. -/
theorem rado3_18_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 18 11 6571 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 18 11 (6571 - 1) c) := by
  have hN : N3 18 11 = 6571 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 18 11 (by norm_num) (by norm_num) rcnf_unsat_18_11,
    rado3_lower 18 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
