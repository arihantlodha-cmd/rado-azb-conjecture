import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_19 : (rcnf 49 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_19.lrat") (by native_decide)

/-- `R₃(49x + 19y = 19z) = 121962`. -/
theorem rado3_49_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 19 121962 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 19 (121962 - 1) c) := by
  have hN : N3 49 19 = 121962 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 19 (by norm_num) (by norm_num) rcnf_unsat_49_19,
    rado3_lower 49 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
