import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_23 : (rcnf 71 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_23.lrat") (by native_decide)

/-- `R₃(71x + 23y = 23z) = 366290`. -/
theorem rado3_71_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 23 366290 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 23 (366290 - 1) c) := by
  have hN : N3 71 23 = 366290 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 23 (by norm_num) (by norm_num) rcnf_unsat_71_23,
    rado3_lower 71 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
