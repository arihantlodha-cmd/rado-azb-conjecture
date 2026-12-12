import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_25_8 : (rcnf 25 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_25_8.lrat") (by native_decide)

/-- `R₃(25x + 8y = 8z) = 16676`. -/
theorem rado3_25_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 25 8 16676 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 25 8 (16676 - 1) c) := by
  have hN : N3 25 8 = 16676 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 25 8 (by norm_num) (by norm_num) rcnf_unsat_25_8,
    rado3_lower 25 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
