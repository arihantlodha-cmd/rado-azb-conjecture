import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_21 : (rcnf 53 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_21.lrat") (by native_decide)

/-- `R₃(53x + 21y = 21z) = 153966`. -/
theorem rado3_53_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 21 153966 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 21 (153966 - 1) c) := by
  have hN : N3 53 21 = 153966 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 21 (by norm_num) (by norm_num) rcnf_unsat_53_21,
    rado3_lower 53 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
