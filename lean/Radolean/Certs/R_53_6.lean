import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_6 : (rcnf 53 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_6.lrat") (by native_decide)

/-- `R₃(53x + 6y = 6z) = 152376`. -/
theorem rado3_53_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 6 152376 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 6 (152376 - 1) c) := by
  have hN : N3 53 6 = 152376 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 6 (by norm_num) (by norm_num) rcnf_unsat_53_6,
    rado3_lower 53 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
