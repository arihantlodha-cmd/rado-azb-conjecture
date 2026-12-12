import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_19 : (rcnf 53 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_19.lrat") (by native_decide)

/-- `R₃(53x + 19y = 19z) = 153754`. -/
theorem rado3_53_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 19 153754 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 19 (153754 - 1) c) := by
  have hN : N3 53 19 = 153754 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 19 (by norm_num) (by norm_num) rcnf_unsat_53_19,
    rado3_lower 53 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
