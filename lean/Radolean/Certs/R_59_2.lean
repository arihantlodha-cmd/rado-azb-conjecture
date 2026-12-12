import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_2 : (rcnf 59 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_2.lrat") (by native_decide)

/-- `R₃(59x + 2y = 2z) = 209156`. -/
theorem rado3_59_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 2 209156 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 2 (209156 - 1) c) := by
  have hN : N3 59 2 = 209156 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 2 (by norm_num) (by norm_num) rcnf_unsat_59_2,
    rado3_lower 59 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
