import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_20 : (rcnf 53 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_20.lrat") (by native_decide)

/-- `R₃(53x + 20y = 20z) = 153860`. -/
theorem rado3_53_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 20 153860 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 20 (153860 - 1) c) := by
  have hN : N3 53 20 = 153860 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 20 (by norm_num) (by norm_num) rcnf_unsat_53_20,
    rado3_lower 53 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
