import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_12 : (rcnf 71 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_12.lrat") (by native_decide)

/-- `R₃(71x + 12y = 12z) = 364728`. -/
theorem rado3_71_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 12 364728 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 12 (364728 - 1) c) := by
  have hN : N3 71 12 = 364728 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 12 (by norm_num) (by norm_num) rcnf_unsat_71_12,
    rado3_lower 71 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
