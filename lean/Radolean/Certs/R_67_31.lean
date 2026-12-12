import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_31 : (rcnf 67 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_31.lrat") (by native_decide)

/-- `R₃(67x + 31y = 31z) = 309474`. -/
theorem rado3_67_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 31 309474 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 31 (309474 - 1) c) := by
  have hN : N3 67 31 = 309474 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 31 (by norm_num) (by norm_num) rcnf_unsat_67_31,
    rado3_lower 67 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
