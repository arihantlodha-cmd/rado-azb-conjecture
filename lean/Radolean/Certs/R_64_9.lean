import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_9 : (rcnf 64 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_9.lrat") (by native_decide)

/-- `R₃(64x + 9y = 9z) = 267457`. -/
theorem rado3_64_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 9 267457 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 9 (267457 - 1) c) := by
  have hN : N3 64 9 = 267457 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 9 (by norm_num) (by norm_num) rcnf_unsat_64_9,
    rado3_lower 64 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
