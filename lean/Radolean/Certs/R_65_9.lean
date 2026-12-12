import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_9 : (rcnf 65 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_9.lrat") (by native_decide)

/-- `R₃(65x + 9y = 9z) = 280086`. -/
theorem rado3_65_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 9 280086 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 9 (280086 - 1) c) := by
  have hN : N3 65 9 = 280086 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 9 (by norm_num) (by norm_num) rcnf_unsat_65_9,
    rado3_lower 65 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
