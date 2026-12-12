import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_3 : (rcnf 65 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_3.lrat") (by native_decide)

/-- `R₃(65x + 3y = 3z) = 279306`. -/
theorem rado3_65_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 3 279306 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 3 (279306 - 1) c) := by
  have hN : N3 65 3 = 279306 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 3 (by norm_num) (by norm_num) rcnf_unsat_65_3,
    rado3_lower 65 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
