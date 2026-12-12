import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_54_19 : (rcnf 54 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_54_19.lrat") (by native_decide)

/-- `R₃(54x + 19y = 19z) = 162487`. -/
theorem rado3_54_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 54 19 162487 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 54 19 (162487 - 1) c) := by
  have hN : N3 54 19 = 162487 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 54 19 (by norm_num) (by norm_num) rcnf_unsat_54_19,
    rado3_lower 54 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
