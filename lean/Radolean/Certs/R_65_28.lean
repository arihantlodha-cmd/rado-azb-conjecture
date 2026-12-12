import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_28 : (rcnf 65 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_28.lrat") (by native_decide)

/-- `R₃(65x + 28y = 28z) = 282556`. -/
theorem rado3_65_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 28 282556 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 28 (282556 - 1) c) := by
  have hN : N3 65 28 = 282556 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 28 (by norm_num) (by norm_num) rcnf_unsat_65_28,
    rado3_lower 65 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
