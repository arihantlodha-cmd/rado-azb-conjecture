import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_13 : (rcnf 31 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_13.lrat") (by native_decide)

/-- `R₃(31x + 13y = 13z) = 31590`. -/
theorem rado3_31_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 13 31590 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 13 (31590 - 1) c) := by
  have hN : N3 31 13 = 31590 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 13 (by norm_num) (by norm_num) rcnf_unsat_31_13,
    rado3_lower 31 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
