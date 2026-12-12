import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_9 : (rcnf 37 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_9.lrat") (by native_decide)

/-- `R₃(37x + 9y = 9z) = 52726`. -/
theorem rado3_37_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 9 52726 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 9 (52726 - 1) c) := by
  have hN : N3 37 9 = 52726 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 9 (by norm_num) (by norm_num) rcnf_unsat_37_9,
    rado3_lower 37 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
