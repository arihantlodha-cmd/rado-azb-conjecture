import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_17_3 : (rcnf 17 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_17_3.lrat") (by native_decide)

/-- `R₃(17x + 3y = 3z) = 5322`. -/
theorem rado3_17_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 17 3 5322 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 17 3 (5322 - 1) c) := by
  have hN : N3 17 3 = 5322 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 17 3 (by norm_num) (by norm_num) rcnf_unsat_17_3,
    rado3_lower 17 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
