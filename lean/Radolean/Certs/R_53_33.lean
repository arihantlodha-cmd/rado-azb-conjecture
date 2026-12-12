import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_33 : (rcnf 53 33).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_33.lrat") (by native_decide)

/-- `R₃(53x + 33y = 33z) = 155238`. -/
theorem rado3_53_33 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 33 155238 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 33 (155238 - 1) c) := by
  have hN : N3 53 33 = 155238 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 33 (by norm_num) (by norm_num) rcnf_unsat_53_33,
    rado3_lower 53 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
