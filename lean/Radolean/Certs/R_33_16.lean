import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_16 : (rcnf 33 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_16.lrat") (by native_decide)

/-- `R₃(33x + 16y = 16z) = 38116`. -/
theorem rado3_33_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 16 38116 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 16 (38116 - 1) c) := by
  have hN : N3 33 16 = 38116 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 16 (by norm_num) (by norm_num) rcnf_unsat_33_16,
    rado3_lower 33 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
