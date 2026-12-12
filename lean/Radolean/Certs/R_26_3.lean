import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_26_3 : (rcnf 26 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_26_3.lrat") (by native_decide)

/-- `R₃(26x + 3y = 3z) = 18435`. -/
theorem rado3_26_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 26 3 18435 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 26 3 (18435 - 1) c) := by
  have hN : N3 26 3 = 18435 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 26 3 (by norm_num) (by norm_num) rcnf_unsat_26_3,
    rado3_lower 26 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
