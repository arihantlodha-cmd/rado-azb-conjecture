import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_22 : (rcnf 71 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_22.lrat") (by native_decide)

/-- `R₃(71x + 22y = 22z) = 366148`. -/
theorem rado3_71_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 22 366148 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 22 (366148 - 1) c) := by
  have hN : N3 71 22 = 366148 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 22 (by norm_num) (by norm_num) rcnf_unsat_71_22,
    rado3_lower 71 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
