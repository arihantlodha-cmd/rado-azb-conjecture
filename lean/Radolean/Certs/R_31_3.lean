import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_3 : (rcnf 31 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_3.lrat") (by native_decide)

/-- `R₃(31x + 3y = 3z) = 30970`. -/
theorem rado3_31_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 3 30970 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 3 (30970 - 1) c) := by
  have hN : N3 31 3 = 30970 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 3 (by norm_num) (by norm_num) rcnf_unsat_31_3,
    rado3_lower 31 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
