import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_16 : (rcnf 29 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_16.lrat") (by native_decide)

/-- `R₃(29x + 16y = 16z) = 26188`. -/
theorem rado3_29_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 16 26188 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 16 (26188 - 1) c) := by
  have hN : N3 29 16 = 26188 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 16 (by norm_num) (by norm_num) rcnf_unsat_29_16,
    rado3_lower 29 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
