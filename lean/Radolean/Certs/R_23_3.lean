import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_23_3 : (rcnf 23 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_23_3.lrat") (by native_decide)

/-- `R₃(23x + 3y = 3z) = 12858`. -/
theorem rado3_23_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 23 3 12858 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 23 3 (12858 - 1) c) := by
  have hN : N3 23 3 = 12858 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 23 3 (by norm_num) (by norm_num) rcnf_unsat_23_3,
    rado3_lower 23 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
