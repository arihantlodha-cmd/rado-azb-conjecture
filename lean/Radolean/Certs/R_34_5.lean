import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_34_5 : (rcnf 34 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_34_5.lrat") (by native_decide)

/-- `R₃(34x + 5y = 5z) = 40835`. -/
theorem rado3_34_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 34 5 40835 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 34 5 (40835 - 1) c) := by
  have hN : N3 34 5 = 40835 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 34 5 (by norm_num) (by norm_num) rcnf_unsat_34_5,
    rado3_lower 34 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
