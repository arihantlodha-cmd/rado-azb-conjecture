import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_13 : (rcnf 64 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_13.lrat") (by native_decide)

/-- `R₃(64x + 13y = 13z) = 267969`. -/
theorem rado3_64_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 13 267969 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 13 (267969 - 1) c) := by
  have hN : N3 64 13 = 267969 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 13 (by norm_num) (by norm_num) rcnf_unsat_64_13,
    rado3_lower 64 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
