import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_14 : (rcnf 71 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_14.lrat") (by native_decide)

/-- `R₃(71x + 14y = 14z) = 365012`. -/
theorem rado3_71_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 14 365012 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 14 (365012 - 1) c) := by
  have hN : N3 71 14 = 365012 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 14 (by norm_num) (by norm_num) rcnf_unsat_71_14,
    rado3_lower 71 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
