import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_5 : (rcnf 49 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_5.lrat") (by native_decide)

/-- `R₃(49x + 5y = 5z) = 120590`. -/
theorem rado3_49_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 5 120590 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 5 (120590 - 1) c) := by
  have hN : N3 49 5 = 120590 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 5 (by norm_num) (by norm_num) rcnf_unsat_49_5,
    rado3_lower 49 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
