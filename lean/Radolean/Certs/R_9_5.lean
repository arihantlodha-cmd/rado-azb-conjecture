import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_9_5 : (rcnf 9 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_9_5.lrat") (by native_decide)

/-- `R₃(9x + 5y = 5z) = 910`. -/
theorem rado3_9_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 9 5 910 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 9 5 (910 - 1) c) := by
  have hN : N3 9 5 = 910 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 9 5 (by norm_num) (by norm_num) rcnf_unsat_9_5,
    rado3_lower 9 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
