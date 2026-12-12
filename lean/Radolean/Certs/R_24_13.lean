import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_24_13 : (rcnf 24 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_24_13.lrat") (by native_decide)

/-- `R₃(24x + 13y = 13z) = 15049`. -/
theorem rado3_24_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 24 13 15049 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 24 13 (15049 - 1) c) := by
  have hN : N3 24 13 = 15049 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 24 13 (by norm_num) (by norm_num) rcnf_unsat_24_13,
    rado3_lower 24 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
