import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_5 : (rcnf 33 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_5.lrat") (by native_decide)

/-- `R₃(33x + 5y = 5z) = 37390`. -/
theorem rado3_33_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 5 37390 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 5 (37390 - 1) c) := by
  have hN : N3 33 5 = 37390 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 5 (by norm_num) (by norm_num) rcnf_unsat_33_5,
    rado3_lower 33 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
