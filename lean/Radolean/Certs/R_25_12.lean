import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_25_12 : (rcnf 25 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_25_12.lrat") (by native_decide)

/-- `R₃(25x + 12y = 12z) = 16876`. -/
theorem rado3_25_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 25 12 16876 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 25 12 (16876 - 1) c) := by
  have hN : N3 25 12 = 16876 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 25 12 (by norm_num) (by norm_num) rcnf_unsat_25_12,
    rado3_lower 25 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
