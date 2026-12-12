import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_15_7 : (rcnf 15 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_15_7.lrat") (by native_decide)

/-- `R₃(15x + 7y = 7z) = 3826`. -/
theorem rado3_15_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 15 7 3826 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 15 7 (3826 - 1) c) := by
  have hN : N3 15 7 = 3826 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 15 7 (by norm_num) (by norm_num) rcnf_unsat_15_7,
    rado3_lower 15 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
