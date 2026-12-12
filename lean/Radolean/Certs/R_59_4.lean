import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_4 : (rcnf 59 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_4.lrat") (by native_decide)

/-- `R₃(59x + 4y = 4z) = 209392`. -/
theorem rado3_59_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 4 209392 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 4 (209392 - 1) c) := by
  have hN : N3 59 4 = 209392 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 4 (by norm_num) (by norm_num) rcnf_unsat_59_4,
    rado3_lower 59 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
