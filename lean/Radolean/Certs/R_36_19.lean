import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_36_19 : (rcnf 36 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_36_19.lrat") (by native_decide)

/-- `R₃(36x + 19y = 19z) = 49357`. -/
theorem rado3_36_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 36 19 49357 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 36 19 (49357 - 1) c) := by
  have hN : N3 36 19 = 49357 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 36 19 (by norm_num) (by norm_num) rcnf_unsat_36_19,
    rado3_lower 36 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
