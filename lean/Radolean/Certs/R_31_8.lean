import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_8 : (rcnf 31 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_8.lrat") (by native_decide)

/-- `R₃(31x + 8y = 8z) = 31280`. -/
theorem rado3_31_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 8 31280 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 8 (31280 - 1) c) := by
  have hN : N3 31 8 = 31280 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 8 (by norm_num) (by norm_num) rcnf_unsat_31_8,
    rado3_lower 31 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
