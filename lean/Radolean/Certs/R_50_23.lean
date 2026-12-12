import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_50_23 : (rcnf 50 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_50_23.lrat") (by native_decide)

/-- `R₃(50x + 23y = 23z) = 129851`. -/
theorem rado3_50_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 50 23 129851 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 50 23 (129851 - 1) c) := by
  have hN : N3 50 23 = 129851 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 50 23 (by norm_num) (by norm_num) rcnf_unsat_50_23,
    rado3_lower 50 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
