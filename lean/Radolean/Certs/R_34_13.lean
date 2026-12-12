import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_34_13 : (rcnf 34 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_34_13.lrat") (by native_decide)

/-- `R₃(34x + 13y = 13z) = 41379`. -/
theorem rado3_34_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 34 13 41379 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 34 13 (41379 - 1) c) := by
  have hN : N3 34 13 = 41379 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 34 13 (by norm_num) (by norm_num) rcnf_unsat_34_13,
    rado3_lower 34 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
