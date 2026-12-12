import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_3 : (rcnf 37 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_3.lrat") (by native_decide)

/-- `R₃(37x + 3y = 3z) = 52282`. -/
theorem rado3_37_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 3 52282 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 3 (52282 - 1) c) := by
  have hN : N3 37 3 = 52282 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 3 (by norm_num) (by norm_num) rcnf_unsat_37_3,
    rado3_lower 37 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
