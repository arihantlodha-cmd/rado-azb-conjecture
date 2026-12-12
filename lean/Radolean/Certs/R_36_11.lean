import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_36_11 : (rcnf 36 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_36_11.lrat") (by native_decide)

/-- `R₃(36x + 11y = 11z) = 48781`. -/
theorem rado3_36_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 36 11 48781 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 36 11 (48781 - 1) c) := by
  have hN : N3 36 11 = 48781 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 36 11 (by norm_num) (by norm_num) rcnf_unsat_36_11,
    rado3_lower 36 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
