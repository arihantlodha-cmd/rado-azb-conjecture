import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_36 : (rcnf 61 36).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_36.lrat") (by native_decide)

/-- `R₃(61x + 36y = 36z) = 235156`. -/
theorem rado3_61_36 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 36 235156 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 36 (235156 - 1) c) := by
  have hN : N3 61 36 = 235156 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 36 (by norm_num) (by norm_num) rcnf_unsat_61_36,
    rado3_lower 61 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
