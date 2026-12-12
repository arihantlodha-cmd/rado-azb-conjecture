import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_15 : (rcnf 59 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_15.lrat") (by native_decide)

/-- `R₃(59x + 15y = 15z) = 210690`. -/
theorem rado3_59_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 15 210690 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 15 (210690 - 1) c) := by
  have hN : N3 59 15 = 210690 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 15 (by norm_num) (by norm_num) rcnf_unsat_59_15,
    rado3_lower 59 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
