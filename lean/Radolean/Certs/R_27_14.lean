import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_14 : (rcnf 27 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_14.lrat") (by native_decide)

/-- `R₃(27x + 14y = 14z) = 21196`. -/
theorem rado3_27_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 14 21196 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 14 (21196 - 1) c) := by
  have hN : N3 27 14 = 21196 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 14 (by norm_num) (by norm_num) rcnf_unsat_27_14,
    rado3_lower 27 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
