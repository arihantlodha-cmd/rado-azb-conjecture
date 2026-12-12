import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_26_9 : (rcnf 26 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_26_9.lrat") (by native_decide)

/-- `R₃(26x + 9y = 9z) = 18747`. -/
theorem rado3_26_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 26 9 18747 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 26 9 (18747 - 1) c) := by
  have hN : N3 26 9 = 18747 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 26 9 (by norm_num) (by norm_num) rcnf_unsat_26_9,
    rado3_lower 26 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
