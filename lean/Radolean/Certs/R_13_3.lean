import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_13_3 : (rcnf 13 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_13_3.lrat") (by native_decide)

/-- `R₃(13x + 3y = 3z) = 2458`. -/
theorem rado3_13_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 13 3 2458 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 13 3 (2458 - 1) c) := by
  have hN : N3 13 3 = 2458 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 13 3 (by norm_num) (by norm_num) rcnf_unsat_13_3,
    rado3_lower 13 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
