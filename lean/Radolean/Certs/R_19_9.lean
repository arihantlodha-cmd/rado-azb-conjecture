import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_19_9 : (rcnf 19 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_19_9.lrat") (by native_decide)

/-- `R₃(19x + 9y = 9z) = 7582`. -/
theorem rado3_19_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 19 9 7582 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 19 9 (7582 - 1) c) := by
  have hN : N3 19 9 = 7582 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 19 9 (by norm_num) (by norm_num) rcnf_unsat_19_9,
    rado3_lower 19 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
