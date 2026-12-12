import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_46_29 : (rcnf 46 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_46_29.lrat") (by native_decide)

/-- `R₃(46x + 29y = 29z) = 102167`. -/
theorem rado3_46_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 46 29 102167 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 46 29 (102167 - 1) c) := by
  have hN : N3 46 29 = 102167 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 46 29 (by norm_num) (by norm_num) rcnf_unsat_46_29,
    rado3_lower 46 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
