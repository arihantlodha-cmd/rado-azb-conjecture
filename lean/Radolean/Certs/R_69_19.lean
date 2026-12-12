import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_19 : (rcnf 69 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_19.lrat") (by native_decide)

/-- `R₃(69x + 19y = 19z) = 335962`. -/
theorem rado3_69_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 19 335962 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 19 (335962 - 1) c) := by
  have hN : N3 69 19 = 335962 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 19 (by norm_num) (by norm_num) rcnf_unsat_69_19,
    rado3_lower 69 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
