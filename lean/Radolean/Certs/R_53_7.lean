import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_7 : (rcnf 53 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_7.lrat") (by native_decide)

/-- `R₃(53x + 7y = 7z) = 152482`. -/
theorem rado3_53_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 7 152482 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 7 (152482 - 1) c) := by
  have hN : N3 53 7 = 152482 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 7 (by norm_num) (by norm_num) rcnf_unsat_53_7,
    rado3_lower 53 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
