import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_8 : (rcnf 67 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_8.lrat") (by native_decide)

/-- `R₃(67x + 8y = 8z) = 306392`. -/
theorem rado3_67_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 8 306392 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 8 (306392 - 1) c) := by
  have hN : N3 67 8 = 306392 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 8 (by norm_num) (by norm_num) rcnf_unsat_67_8,
    rado3_lower 67 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
