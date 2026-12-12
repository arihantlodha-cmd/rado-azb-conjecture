import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_14 : (rcnf 53 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_14.lrat") (by native_decide)

/-- `R₃(53x + 14y = 14z) = 153224`. -/
theorem rado3_53_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 14 153224 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 14 (153224 - 1) c) := by
  have hN : N3 53 14 = 153224 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 14 (by norm_num) (by norm_num) rcnf_unsat_53_14,
    rado3_lower 53 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
