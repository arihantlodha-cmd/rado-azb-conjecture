import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_36 : (rcnf 59 36).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_36.lrat") (by native_decide)

/-- `R₃(59x + 36y = 36z) = 213168`. -/
theorem rado3_59_36 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 36 213168 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 36 (213168 - 1) c) := by
  have hN : N3 59 36 = 213168 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 36 (by norm_num) (by norm_num) rcnf_unsat_59_36,
    rado3_lower 59 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
