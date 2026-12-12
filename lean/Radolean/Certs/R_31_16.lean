import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_16 : (rcnf 31 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_16.lrat") (by native_decide)

/-- `R₃(31x + 16y = 16z) = 31776`. -/
theorem rado3_31_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 16 31776 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 16 (31776 - 1) c) := by
  have hN : N3 31 16 = 31776 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 16 (by norm_num) (by norm_num) rcnf_unsat_31_16,
    rado3_lower 31 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
