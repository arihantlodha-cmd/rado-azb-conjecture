import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_41 : (rcnf 71 41).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_41.lrat") (by native_decide)

/-- `R₃(71x + 41y = 41z) = 368846`. -/
theorem rado3_71_41 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 41 368846 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 41 (368846 - 1) c) := by
  have hN : N3 71 41 = 368846 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 41 (by norm_num) (by norm_num) rcnf_unsat_71_41,
    rado3_lower 71 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
