import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_12 : (rcnf 37 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_12.lrat") (by native_decide)

/-- `R₃(37x + 12y = 12z) = 52948`. -/
theorem rado3_37_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 12 52948 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 12 (52948 - 1) c) := by
  have hN : N3 37 12 = 52948 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 12 (by norm_num) (by norm_num) rcnf_unsat_37_12,
    rado3_lower 37 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
