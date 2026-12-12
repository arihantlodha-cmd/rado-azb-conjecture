import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_13 : (rcnf 33 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_13.lrat") (by native_decide)

/-- `R₃(33x + 13y = 13z) = 37918`. -/
theorem rado3_33_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 13 37918 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 13 (37918 - 1) c) := by
  have hN : N3 33 13 = 37918 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 13 (by norm_num) (by norm_num) rcnf_unsat_33_13,
    rado3_lower 33 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
