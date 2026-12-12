import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_11 : (rcnf 45 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_11.lrat") (by native_decide)

/-- `R₃(45x + 11y = 11z) = 94186`. -/
theorem rado3_45_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 11 94186 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 11 (94186 - 1) c) := by
  have hN : N3 45 11 = 94186 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 11 (by norm_num) (by norm_num) rcnf_unsat_45_11,
    rado3_lower 45 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
