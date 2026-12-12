import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_54_25 : (rcnf 54 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_54_25.lrat") (by native_decide)

/-- `R₃(54x + 25y = 25z) = 163135`. -/
theorem rado3_54_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 54 25 163135 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 54 25 (163135 - 1) c) := by
  have hN : N3 54 25 = 163135 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 54 25 (by norm_num) (by norm_num) rcnf_unsat_54_25,
    rado3_lower 54 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
