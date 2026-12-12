import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_3 : (rcnf 64 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_3.lrat") (by native_decide)

/-- `R₃(64x + 3y = 3z) = 266689`. -/
theorem rado3_64_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 3 266689 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 3 (266689 - 1) c) := by
  have hN : N3 64 3 = 266689 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 3 (by norm_num) (by norm_num) rcnf_unsat_64_3,
    rado3_lower 64 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
