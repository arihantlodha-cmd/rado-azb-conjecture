import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_15 : (rcnf 41 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_15.lrat") (by native_decide)

/-- `R₃(41x + 15y = 15z) = 71874`. -/
theorem rado3_41_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 15 71874 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 15 (71874 - 1) c) := by
  have hN : N3 41 15 = 71874 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 15 (by norm_num) (by norm_num) rcnf_unsat_41_15,
    rado3_lower 41 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
