import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_66_35 : (rcnf 66 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_66_35.lrat") (by native_decide)

/-- `R₃(66x + 35y = 35z) = 296539`. -/
theorem rado3_66_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 66 35 296539 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 66 35 (296539 - 1) c) := by
  have hN : N3 66 35 = 296539 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 66 35 (by norm_num) (by norm_num) rcnf_unsat_66_35,
    rado3_lower 66 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
