import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_34_15 : (rcnf 34 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_34_15.lrat") (by native_decide)

/-- `R₃(34x + 15y = 15z) = 41515`. -/
theorem rado3_34_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 34 15 41515 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 34 15 (41515 - 1) c) := by
  have hN : N3 34 15 = 41515 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 34 15 (by norm_num) (by norm_num) rcnf_unsat_34_15,
    rado3_lower 34 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
