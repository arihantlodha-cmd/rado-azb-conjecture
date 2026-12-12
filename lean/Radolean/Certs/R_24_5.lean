import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_24_5 : (rcnf 24 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_24_5.lrat") (by native_decide)

/-- `R₃(24x + 5y = 5z) = 14665`. -/
theorem rado3_24_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 24 5 14665 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 24 5 (14665 - 1) c) := by
  have hN : N3 24 5 = 14665 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 24 5 (by norm_num) (by norm_num) rcnf_unsat_24_5,
    rado3_lower 24 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
