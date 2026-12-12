import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_25_11 : (rcnf 25 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_25_11.lrat") (by native_decide)

/-- `R₃(25x + 11y = 11z) = 16826`. -/
theorem rado3_25_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 25 11 16826 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 25 11 (16826 - 1) c) := by
  have hN : N3 25 11 = 16826 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 25 11 (by norm_num) (by norm_num) rcnf_unsat_25_11,
    rado3_lower 25 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
