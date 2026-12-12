import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_22 : (rcnf 41 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_22.lrat") (by native_decide)

/-- `R₃(41x + 22y = 22z) = 72448`. -/
theorem rado3_41_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 22 72448 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 22 (72448 - 1) c) := by
  have hN : N3 41 22 = 72448 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 22 (by norm_num) (by norm_num) rcnf_unsat_41_22,
    rado3_lower 41 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
