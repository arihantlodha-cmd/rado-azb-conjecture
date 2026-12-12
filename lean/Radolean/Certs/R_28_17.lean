import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_28_17 : (rcnf 28 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_28_17.lrat") (by native_decide)

/-- `R₃(28x + 17y = 17z) = 23717`. -/
theorem rado3_28_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 28 17 23717 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 28 17 (23717 - 1) c) := by
  have hN : N3 28 17 = 23717 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 28 17 (by norm_num) (by norm_num) rcnf_unsat_28_17,
    rado3_lower 28 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
