import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_25 : (rcnf 51 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_25.lrat") (by native_decide)

/-- `R₃(51x + 25y = 25z) = 137854`. -/
theorem rado3_51_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 25 137854 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 25 (137854 - 1) c) := by
  have hN : N3 51 25 = 137854 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 25 (by norm_num) (by norm_num) rcnf_unsat_51_25,
    rado3_lower 51 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
