import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_17 : (rcnf 65 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_17.lrat") (by native_decide)

/-- `R₃(65x + 17y = 17z) = 281126`. -/
theorem rado3_65_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 17 281126 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 17 (281126 - 1) c) := by
  have hN : N3 65 17 = 281126 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 17 (by norm_num) (by norm_num) rcnf_unsat_65_17,
    rado3_lower 65 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
