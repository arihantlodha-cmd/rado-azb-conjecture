import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_10 : (rcnf 53 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_10.lrat") (by native_decide)

/-- `R₃(53x + 10y = 10z) = 152800`. -/
theorem rado3_53_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 10 152800 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 10 (152800 - 1) c) := by
  have hN : N3 53 10 = 152800 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 10 (by norm_num) (by norm_num) rcnf_unsat_53_10,
    rado3_lower 53 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
