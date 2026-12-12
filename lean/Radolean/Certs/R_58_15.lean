import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_15 : (rcnf 58 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_15.lrat") (by native_decide)

/-- `R₃(58x + 15y = 15z) = 200275`. -/
theorem rado3_58_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 15 200275 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 15 (200275 - 1) c) := by
  have hN : N3 58 15 = 200275 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 15 (by norm_num) (by norm_num) rcnf_unsat_58_15,
    rado3_lower 58 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
