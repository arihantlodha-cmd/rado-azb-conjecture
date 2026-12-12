import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_11 : (rcnf 51 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_11.lrat") (by native_decide)

/-- `R₃(51x + 11y = 11z) = 136426`. -/
theorem rado3_51_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 11 136426 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 11 (136426 - 1) c) := by
  have hN : N3 51 11 = 136426 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 11 (by norm_num) (by norm_num) rcnf_unsat_51_11,
    rado3_lower 51 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
