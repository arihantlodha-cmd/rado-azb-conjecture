import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_66_29 : (rcnf 66 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_66_29.lrat") (by native_decide)

/-- `R₃(66x + 29y = 29z) = 295747`. -/
theorem rado3_66_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 66 29 295747 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 66 29 (295747 - 1) c) := by
  have hN : N3 66 29 = 295747 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 66 29 (by norm_num) (by norm_num) rcnf_unsat_66_29,
    rado3_lower 66 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
