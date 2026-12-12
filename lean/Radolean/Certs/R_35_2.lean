import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_35_2 : (rcnf 35 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_35_2.lrat") (by native_decide)

/-- `R₃(35x + 2y = 2z) = 44276`. -/
theorem rado3_35_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 35 2 44276 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 35 2 (44276 - 1) c) := by
  have hN : N3 35 2 = 44276 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 35 2 (by norm_num) (by norm_num) rcnf_unsat_35_2,
    rado3_lower 35 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
