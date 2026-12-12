import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_19 : (rcnf 56 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_19.lrat") (by native_decide)

/-- `R₃(56x + 19y = 19z) = 180937`. -/
theorem rado3_56_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 19 180937 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 19 (180937 - 1) c) := by
  have hN : N3 56 19 = 180937 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 19 (by norm_num) (by norm_num) rcnf_unsat_56_19,
    rado3_lower 56 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
