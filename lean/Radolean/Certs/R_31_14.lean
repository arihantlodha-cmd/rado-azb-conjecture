import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_14 : (rcnf 31 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_14.lrat") (by native_decide)

/-- `R₃(31x + 14y = 14z) = 31652`. -/
theorem rado3_31_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 14 31652 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 14 (31652 - 1) c) := by
  have hN : N3 31 14 = 31652 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 14 (by norm_num) (by norm_num) rcnf_unsat_31_14,
    rado3_lower 31 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
