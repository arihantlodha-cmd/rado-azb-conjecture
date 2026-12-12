import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_23 : (rcnf 65 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_23.lrat") (by native_decide)

/-- `R₃(65x + 23y = 23z) = 281906`. -/
theorem rado3_65_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 23 281906 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 23 (281906 - 1) c) := by
  have hN : N3 65 23 = 281906 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 23 (by norm_num) (by norm_num) rcnf_unsat_65_23,
    rado3_lower 65 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
