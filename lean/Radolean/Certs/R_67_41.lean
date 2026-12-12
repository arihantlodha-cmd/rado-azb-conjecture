import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_41 : (rcnf 67 41).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_41.lrat") (by native_decide)

/-- `R₃(67x + 41y = 41z) = 310814`. -/
theorem rado3_67_41 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 41 310814 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 41 (310814 - 1) c) := by
  have hN : N3 67 41 = 310814 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 41 (by norm_num) (by norm_num) rcnf_unsat_67_41,
    rado3_lower 67 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
