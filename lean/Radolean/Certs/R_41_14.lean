import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_14 : (rcnf 41 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_14.lrat") (by native_decide)

/-- `R₃(41x + 14y = 14z) = 71792`. -/
theorem rado3_41_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 14 71792 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 14 (71792 - 1) c) := by
  have hN : N3 41 14 = 71792 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 14 (by norm_num) (by norm_num) rcnf_unsat_41_14,
    rado3_lower 41 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
