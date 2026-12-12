import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_27 : (rcnf 53 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_27.lrat") (by native_decide)

/-- `R₃(53x + 27y = 27z) = 154602`. -/
theorem rado3_53_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 27 154602 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 27 (154602 - 1) c) := by
  have hN : N3 53 27 = 154602 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 27 (by norm_num) (by norm_num) rcnf_unsat_53_27,
    rado3_lower 53 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
