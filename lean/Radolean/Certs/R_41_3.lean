import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_3 : (rcnf 41 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_3.lrat") (by native_decide)

/-- `R₃(41x + 3y = 3z) = 70890`. -/
theorem rado3_41_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 3 70890 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 3 (70890 - 1) c) := by
  have hN : N3 41 3 = 70890 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 3 (by norm_num) (by norm_num) rcnf_unsat_41_3,
    rado3_lower 41 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
