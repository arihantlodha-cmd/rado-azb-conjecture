import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_19 : (rcnf 31 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_19.lrat") (by native_decide)

/-- `R₃(31x + 19y = 19z) = 31962`. -/
theorem rado3_31_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 19 31962 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 19 (31962 - 1) c) := by
  have hN : N3 31 19 = 31962 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 19 (by norm_num) (by norm_num) rcnf_unsat_31_19,
    rado3_lower 31 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
