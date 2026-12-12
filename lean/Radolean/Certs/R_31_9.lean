import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_9 : (rcnf 31 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_9.lrat") (by native_decide)

/-- `R₃(31x + 9y = 9z) = 31342`. -/
theorem rado3_31_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 9 31342 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 9 (31342 - 1) c) := by
  have hN : N3 31 9 = 31342 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 9 (by norm_num) (by norm_num) rcnf_unsat_31_9,
    rado3_lower 31 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
