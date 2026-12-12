import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_34_9 : (rcnf 34 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_34_9.lrat") (by native_decide)

/-- `R₃(34x + 9y = 9z) = 41107`. -/
theorem rado3_34_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 34 9 41107 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 34 9 (41107 - 1) c) := by
  have hN : N3 34 9 = 41107 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 34 9 (by norm_num) (by norm_num) rcnf_unsat_34_9,
    rado3_lower 34 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
