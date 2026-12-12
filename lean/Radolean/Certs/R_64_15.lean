import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_15 : (rcnf 64 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_15.lrat") (by native_decide)

/-- `R₃(64x + 15y = 15z) = 268225`. -/
theorem rado3_64_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 15 268225 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 15 (268225 - 1) c) := by
  have hN : N3 64 15 = 268225 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 15 (by norm_num) (by norm_num) rcnf_unsat_64_15,
    rado3_lower 64 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
