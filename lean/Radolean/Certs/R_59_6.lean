import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_6 : (rcnf 59 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_6.lrat") (by native_decide)

/-- `R₃(59x + 6y = 6z) = 209628`. -/
theorem rado3_59_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 6 209628 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 6 (209628 - 1) c) := by
  have hN : N3 59 6 = 209628 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 6 (by norm_num) (by norm_num) rcnf_unsat_59_6,
    rado3_lower 59 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
