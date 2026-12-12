import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_9 : (rcnf 41 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_9.lrat") (by native_decide)

/-- `R₃(41x + 9y = 9z) = 71382`. -/
theorem rado3_41_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 9 71382 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 9 (71382 - 1) c) := by
  have hN : N3 41 9 = 71382 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 9 (by norm_num) (by norm_num) rcnf_unsat_41_9,
    rado3_lower 41 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
