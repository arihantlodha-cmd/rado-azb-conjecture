import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_54_31 : (rcnf 54 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_54_31.lrat") (by native_decide)

/-- `R₃(54x + 31y = 31z) = 163783`. -/
theorem rado3_54_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 54 31 163783 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 54 31 (163783 - 1) c) := by
  have hN : N3 54 31 = 163783 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 54 31 (by norm_num) (by norm_num) rcnf_unsat_54_31,
    rado3_lower 54 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
