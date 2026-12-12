import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_36 : (rcnf 71 36).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_36.lrat") (by native_decide)

/-- `R₃(71x + 36y = 36z) = 368136`. -/
theorem rado3_71_36 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 36 368136 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 36 (368136 - 1) c) := by
  have hN : N3 71 36 = 368136 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 36 (by norm_num) (by norm_num) rcnf_unsat_71_36,
    rado3_lower 71 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
