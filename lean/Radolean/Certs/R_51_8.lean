import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_8 : (rcnf 51 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_8.lrat") (by native_decide)

/-- `R₃(51x + 8y = 8z) = 136120`. -/
theorem rado3_51_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 8 136120 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 8 (136120 - 1) c) := by
  have hN : N3 51 8 = 136120 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 8 (by norm_num) (by norm_num) rcnf_unsat_51_8,
    rado3_lower 51 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
