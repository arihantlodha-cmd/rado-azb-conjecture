import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_34_21 : (rcnf 34 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_34_21.lrat") (by native_decide)

/-- `R₃(34x + 21y = 21z) = 41923`. -/
theorem rado3_34_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 34 21 41923 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 34 21 (41923 - 1) c) := by
  have hN : N3 34 21 = 41923 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 34 21 (by norm_num) (by norm_num) rcnf_unsat_34_21,
    rado3_lower 34 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
