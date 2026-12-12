import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_11 : (rcnf 64 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_11.lrat") (by native_decide)

/-- `R₃(64x + 11y = 11z) = 267713`. -/
theorem rado3_64_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 11 267713 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 11 (267713 - 1) c) := by
  have hN : N3 64 11 = 267713 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 11 (by norm_num) (by norm_num) rcnf_unsat_64_11,
    rado3_lower 64 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
