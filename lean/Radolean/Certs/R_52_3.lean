import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_3 : (rcnf 52 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_3.lrat") (by native_decide)

/-- `R₃(52x + 3y = 3z) = 143677`. -/
theorem rado3_52_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 3 143677 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 3 (143677 - 1) c) := by
  have hN : N3 52 3 = 143677 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 3 (by norm_num) (by norm_num) rcnf_unsat_52_3,
    rado3_lower 52 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
