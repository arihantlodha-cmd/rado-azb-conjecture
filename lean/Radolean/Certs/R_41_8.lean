import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_8 : (rcnf 41 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_8.lrat") (by native_decide)

/-- `R₃(41x + 8y = 8z) = 71300`. -/
theorem rado3_41_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 8 71300 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 8 (71300 - 1) c) := by
  have hN : N3 41 8 = 71300 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 8 (by norm_num) (by norm_num) rcnf_unsat_41_8,
    rado3_lower 41 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
