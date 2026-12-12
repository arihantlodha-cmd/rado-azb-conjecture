import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_33 : (rcnf 70 33).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_33.lrat") (by native_decide)

/-- `R₃(70x + 33y = 33z) = 352591`. -/
theorem rado3_70_33 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 33 352591 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 33 (352591 - 1) c) := by
  have hN : N3 70 33 = 352591 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 33 (by norm_num) (by norm_num) rcnf_unsat_70_33,
    rado3_lower 70 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
