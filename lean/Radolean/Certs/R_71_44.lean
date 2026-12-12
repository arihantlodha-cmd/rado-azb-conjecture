import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_44 : (rcnf 71 44).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_44.lrat") (by native_decide)

/-- `R₃(71x + 44y = 44z) = 369272`. -/
theorem rado3_71_44 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 44 369272 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 44 (369272 - 1) c) := by
  have hN : N3 71 44 = 369272 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 44 (by norm_num) (by norm_num) rcnf_unsat_71_44,
    rado3_lower 71 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
