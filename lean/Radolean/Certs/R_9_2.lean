import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_9_2 : (rcnf 9 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_9_2.lrat") (by native_decide)

/-- `R₃(9x + 2y = 2z) = 856`. -/
theorem rado3_9_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 9 2 856 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 9 2 (856 - 1) c) := by
  have hN : N3 9 2 = 856 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 9 2 (by norm_num) (by norm_num) rcnf_unsat_9_2,
    rado3_lower 9 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
