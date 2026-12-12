import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_5 : (rcnf 31 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_5.lrat") (by native_decide)

/-- `R₃(31x + 5y = 5z) = 31094`. -/
theorem rado3_31_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 5 31094 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 5 (31094 - 1) c) := by
  have hN : N3 31 5 = 31094 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 5 (by norm_num) (by norm_num) rcnf_unsat_31_5,
    rado3_lower 31 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
