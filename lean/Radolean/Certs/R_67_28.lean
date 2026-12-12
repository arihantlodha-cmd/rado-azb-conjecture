import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_28 : (rcnf 67 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_28.lrat") (by native_decide)

/-- `R₃(67x + 28y = 28z) = 309072`. -/
theorem rado3_67_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 28 309072 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 28 (309072 - 1) c) := by
  have hN : N3 67 28 = 309072 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 28 (by norm_num) (by norm_num) rcnf_unsat_67_28,
    rado3_lower 67 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
