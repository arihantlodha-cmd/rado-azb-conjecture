import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_22 : (rcnf 45 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_22.lrat") (by native_decide)

/-- `R₃(45x + 22y = 22z) = 95176`. -/
theorem rado3_45_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 22 95176 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 22 (95176 - 1) c) := by
  have hN : N3 45 22 = 95176 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 22 (by norm_num) (by norm_num) rcnf_unsat_45_22,
    rado3_lower 45 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
