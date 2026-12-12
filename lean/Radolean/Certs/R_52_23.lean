import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_23 : (rcnf 52 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_23.lrat") (by native_decide)

/-- `R₃(52x + 23y = 23z) = 145757`. -/
theorem rado3_52_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 23 145757 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 23 (145757 - 1) c) := by
  have hN : N3 52 23 = 145757 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 23 (by norm_num) (by norm_num) rcnf_unsat_52_23,
    rado3_lower 52 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
