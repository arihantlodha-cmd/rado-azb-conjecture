import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_3 : (rcnf 56 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_3.lrat") (by native_decide)

/-- `R₃(56x + 3y = 3z) = 179145`. -/
theorem rado3_56_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 3 179145 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 3 (179145 - 1) c) := by
  have hN : N3 56 3 = 179145 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 3 (by norm_num) (by norm_num) rcnf_unsat_56_3,
    rado3_lower 56 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
