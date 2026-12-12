import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_22 : (rcnf 59 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_22.lrat") (by native_decide)

/-- `R₃(59x + 22y = 22z) = 211516`. -/
theorem rado3_59_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 22 211516 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 22 (211516 - 1) c) := by
  have hN : N3 59 22 = 211516 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 22 (by norm_num) (by norm_num) rcnf_unsat_59_22,
    rado3_lower 59 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
