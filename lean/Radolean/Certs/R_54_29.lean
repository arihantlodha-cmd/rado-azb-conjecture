import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_54_29 : (rcnf 54 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_54_29.lrat") (by native_decide)

/-- `R₃(54x + 29y = 29z) = 163567`. -/
theorem rado3_54_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 54 29 163567 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 54 29 (163567 - 1) c) := by
  have hN : N3 54 29 = 163567 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 54 29 (by norm_num) (by norm_num) rcnf_unsat_54_29,
    rado3_lower 54 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
