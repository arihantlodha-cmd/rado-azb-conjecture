import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_31 : (rcnf 70 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_31.lrat") (by native_decide)

/-- `R₃(70x + 31y = 31z) = 352311`. -/
theorem rado3_70_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 31 352311 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 31 (352311 - 1) c) := by
  have hN : N3 70 31 = 352311 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 31 (by norm_num) (by norm_num) rcnf_unsat_70_31,
    rado3_lower 70 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
