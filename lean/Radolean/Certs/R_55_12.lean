import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_12 : (rcnf 55 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_12.lrat") (by native_decide)

/-- `R₃(55x + 12y = 12z) = 170776`. -/
theorem rado3_55_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 12 170776 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 12 (170776 - 1) c) := by
  have hN : N3 55 12 = 170776 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 12 (by norm_num) (by norm_num) rcnf_unsat_55_12,
    rado3_lower 55 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
