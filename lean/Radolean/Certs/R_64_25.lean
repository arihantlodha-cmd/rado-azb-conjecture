import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_25 : (rcnf 64 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_25.lrat") (by native_decide)

/-- `R₃(64x + 25y = 25z) = 269505`. -/
theorem rado3_64_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 25 269505 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 25 (269505 - 1) c) := by
  have hN : N3 64 25 = 269505 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 25 (by norm_num) (by norm_num) rcnf_unsat_64_25,
    rado3_lower 64 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
