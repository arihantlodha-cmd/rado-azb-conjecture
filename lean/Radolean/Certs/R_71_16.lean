import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_16 : (rcnf 71 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_16.lrat") (by native_decide)

/-- `R₃(71x + 16y = 16z) = 365296`. -/
theorem rado3_71_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 16 365296 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 16 (365296 - 1) c) := by
  have hN : N3 71 16 = 365296 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 16 (by norm_num) (by norm_num) rcnf_unsat_71_16,
    rado3_lower 71 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
