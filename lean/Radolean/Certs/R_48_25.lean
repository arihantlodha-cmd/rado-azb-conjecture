import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_48_25 : (rcnf 48 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_48_25.lrat") (by native_decide)

/-- `R₃(48x + 25y = 25z) = 115345`. -/
theorem rado3_48_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 48 25 115345 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 48 25 (115345 - 1) c) := by
  have hN : N3 48 25 = 115345 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 48 25 (by norm_num) (by norm_num) rcnf_unsat_48_25,
    rado3_lower 48 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
