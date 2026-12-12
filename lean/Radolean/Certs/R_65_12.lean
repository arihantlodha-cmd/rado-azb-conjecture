import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_12 : (rcnf 65 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_12.lrat") (by native_decide)

/-- `R₃(65x + 12y = 12z) = 280476`. -/
theorem rado3_65_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 12 280476 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 12 (280476 - 1) c) := by
  have hN : N3 65 12 = 280476 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 12 (by norm_num) (by norm_num) rcnf_unsat_65_12,
    rado3_lower 65 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
