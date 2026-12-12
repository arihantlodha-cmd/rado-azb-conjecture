import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_35_12 : (rcnf 35 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_35_12.lrat") (by native_decide)

/-- `R₃(35x + 12y = 12z) = 44976`. -/
theorem rado3_35_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 35 12 44976 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 35 12 (44976 - 1) c) := by
  have hN : N3 35 12 = 44976 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 35 12 (by norm_num) (by norm_num) rcnf_unsat_35_12,
    rado3_lower 35 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
