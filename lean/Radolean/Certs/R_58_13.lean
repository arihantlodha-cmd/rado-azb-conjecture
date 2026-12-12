import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_13 : (rcnf 58 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_13.lrat") (by native_decide)

/-- `R₃(58x + 13y = 13z) = 200043`. -/
theorem rado3_58_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 13 200043 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 13 (200043 - 1) c) := by
  have hN : N3 58 13 = 200043 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 13 (by norm_num) (by norm_num) rcnf_unsat_58_13,
    rado3_lower 58 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
