import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_23 : (rcnf 70 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_23.lrat") (by native_decide)

/-- `R₃(70x + 23y = 23z) = 351191`. -/
theorem rado3_70_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 23 351191 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 23 (351191 - 1) c) := by
  have hN : N3 70 23 = 351191 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 23 (by norm_num) (by norm_num) rcnf_unsat_70_23,
    rado3_lower 70 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
