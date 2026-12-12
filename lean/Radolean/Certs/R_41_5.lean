import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_5 : (rcnf 41 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_5.lrat") (by native_decide)

/-- `R₃(41x + 5y = 5z) = 71054`. -/
theorem rado3_41_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 5 71054 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 5 (71054 - 1) c) := by
  have hN : N3 41 5 = 71054 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 5 (by norm_num) (by norm_num) rcnf_unsat_41_5,
    rado3_lower 41 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
