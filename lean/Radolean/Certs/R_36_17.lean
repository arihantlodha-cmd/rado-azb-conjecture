import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_36_17 : (rcnf 36 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_36_17.lrat") (by native_decide)

/-- `R₃(36x + 17y = 17z) = 49213`. -/
theorem rado3_36_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 36 17 49213 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 36 17 (49213 - 1) c) := by
  have hN : N3 36 17 = 49213 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 36 17 (by norm_num) (by norm_num) rcnf_unsat_36_17,
    rado3_lower 36 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
