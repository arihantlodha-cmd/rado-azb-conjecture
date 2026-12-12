import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_13 : (rcnf 53 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_13.lrat") (by native_decide)

/-- `R₃(53x + 13y = 13z) = 153118`. -/
theorem rado3_53_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 13 153118 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 13 (153118 - 1) c) := by
  have hN : N3 53 13 = 153118 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 13 (by norm_num) (by norm_num) rcnf_unsat_53_13,
    rado3_lower 53 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
