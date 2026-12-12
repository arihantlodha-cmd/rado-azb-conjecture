import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_17 : (rcnf 70 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_17.lrat") (by native_decide)

/-- `R₃(70x + 17y = 17z) = 350351`. -/
theorem rado3_70_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 17 350351 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 17 (350351 - 1) c) := by
  have hN : N3 70 17 = 350351 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 17 (by norm_num) (by norm_num) rcnf_unsat_70_17,
    rado3_lower 70 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
