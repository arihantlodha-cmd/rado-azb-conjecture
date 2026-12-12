import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_20_7 : (rcnf 20 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_20_7.lrat") (by native_decide)

/-- `R₃(20x + 7y = 7z) = 8701`. -/
theorem rado3_20_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 20 7 8701 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 20 7 (8701 - 1) c) := by
  have hN : N3 20 7 = 8701 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 20 7 (by norm_num) (by norm_num) rcnf_unsat_20_7,
    rado3_lower 20 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
