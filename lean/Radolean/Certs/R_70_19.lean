import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_19 : (rcnf 70 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_19.lrat") (by native_decide)

/-- `R₃(70x + 19y = 19z) = 350631`. -/
theorem rado3_70_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 19 350631 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 19 (350631 - 1) c) := by
  have hN : N3 70 19 = 350631 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 19 (by norm_num) (by norm_num) rcnf_unsat_70_19,
    rado3_lower 70 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
