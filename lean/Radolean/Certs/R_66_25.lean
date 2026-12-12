import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_66_25 : (rcnf 66 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_66_25.lrat") (by native_decide)

/-- `R₃(66x + 25y = 25z) = 295219`. -/
theorem rado3_66_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 66 25 295219 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 66 25 (295219 - 1) c) := by
  have hN : N3 66 25 = 295219 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 66 25 (by norm_num) (by norm_num) rcnf_unsat_66_25,
    rado3_lower 66 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
