import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_48_19 : (rcnf 48 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_48_19.lrat") (by native_decide)

/-- `R₃(48x + 19y = 19z) = 114769`. -/
theorem rado3_48_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 48 19 114769 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 48 19 (114769 - 1) c) := by
  have hN : N3 48 19 = 114769 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 48 19 (by norm_num) (by norm_num) rcnf_unsat_48_19,
    rado3_lower 48 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
