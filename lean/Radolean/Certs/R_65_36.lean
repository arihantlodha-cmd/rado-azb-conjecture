import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_36 : (rcnf 65 36).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_36.lrat") (by native_decide)

/-- `R₃(65x + 36y = 36z) = 283596`. -/
theorem rado3_65_36 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 36 283596 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 36 (283596 - 1) c) := by
  have hN : N3 65 36 = 283596 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 36 (by norm_num) (by norm_num) rcnf_unsat_65_36,
    rado3_lower 65 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
