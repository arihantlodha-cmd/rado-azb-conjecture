import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_34_11 : (rcnf 34 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_34_11.lrat") (by native_decide)

/-- `R₃(34x + 11y = 11z) = 41243`. -/
theorem rado3_34_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 34 11 41243 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 34 11 (41243 - 1) c) := by
  have hN : N3 34 11 = 41243 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 34 11 (by norm_num) (by norm_num) rcnf_unsat_34_11,
    rado3_lower 34 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
