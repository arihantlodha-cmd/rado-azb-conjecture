import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_7 : (rcnf 64 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_7.lrat") (by native_decide)

/-- `R₃(64x + 7y = 7z) = 267201`. -/
theorem rado3_64_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 7 267201 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 7 (267201 - 1) c) := by
  have hN : N3 64 7 = 267201 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 7 (by norm_num) (by norm_num) rcnf_unsat_64_7,
    rado3_lower 64 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
