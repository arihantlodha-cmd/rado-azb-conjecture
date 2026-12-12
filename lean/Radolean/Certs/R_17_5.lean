import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_17_5 : (rcnf 17 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_17_5.lrat") (by native_decide)

/-- `R₃(17x + 5y = 5z) = 5390`. -/
theorem rado3_17_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 17 5 5390 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 17 5 (5390 - 1) c) := by
  have hN : N3 17 5 = 5390 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 17 5 (by norm_num) (by norm_num) rcnf_unsat_17_5,
    rado3_lower 17 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
