import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_16 : (rcnf 59 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_16.lrat") (by native_decide)

/-- `R₃(59x + 16y = 16z) = 210808`. -/
theorem rado3_59_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 16 210808 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 16 (210808 - 1) c) := by
  have hN : N3 59 16 = 210808 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 16 (by norm_num) (by norm_num) rcnf_unsat_59_16,
    rado3_lower 59 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
