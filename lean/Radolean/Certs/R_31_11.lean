import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_11 : (rcnf 31 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_11.lrat") (by native_decide)

/-- `R₃(31x + 11y = 11z) = 31466`. -/
theorem rado3_31_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 11 31466 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 11 (31466 - 1) c) := by
  have hN : N3 31 11 = 31466 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 11 (by norm_num) (by norm_num) rcnf_unsat_31_11,
    rado3_lower 31 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
