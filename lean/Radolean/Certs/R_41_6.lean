import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_6 : (rcnf 41 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_6.lrat") (by native_decide)

/-- `R₃(41x + 6y = 6z) = 71136`. -/
theorem rado3_41_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 6 71136 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 6 (71136 - 1) c) := by
  have hN : N3 41 6 = 71136 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 6 (by norm_num) (by norm_num) rcnf_unsat_41_6,
    rado3_lower 41 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
