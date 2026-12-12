import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_23_5 : (rcnf 23 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_23_5.lrat") (by native_decide)

/-- `R₃(23x + 5y = 5z) = 12950`. -/
theorem rado3_23_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 23 5 12950 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 23 5 (12950 - 1) c) := by
  have hN : N3 23 5 = 12950 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 23 5 (by norm_num) (by norm_num) rcnf_unsat_23_5,
    rado3_lower 23 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
