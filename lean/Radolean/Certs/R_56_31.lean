import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_31 : (rcnf 56 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_31.lrat") (by native_decide)

/-- `R₃(56x + 31y = 31z) = 182281`. -/
theorem rado3_56_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 31 182281 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 31 (182281 - 1) c) := by
  have hN : N3 56 31 = 182281 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 31 (by norm_num) (by norm_num) rcnf_unsat_56_31,
    rado3_lower 56 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
