import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_22 : (rcnf 53 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_22.lrat") (by native_decide)

/-- `R₃(53x + 22y = 22z) = 154072`. -/
theorem rado3_53_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 22 154072 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 22 (154072 - 1) c) := by
  have hN : N3 53 22 = 154072 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 22 (by norm_num) (by norm_num) rcnf_unsat_53_22,
    rado3_lower 53 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
