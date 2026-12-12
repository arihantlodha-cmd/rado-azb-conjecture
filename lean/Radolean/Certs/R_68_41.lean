import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_41 : (rcnf 68 41).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_41.lrat") (by native_decide)

/-- `R₃(68x + 41y = 41z) = 324701`. -/
theorem rado3_68_41 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 41 324701 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 41 (324701 - 1) c) := by
  have hN : N3 68 41 = 324701 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 41 (by norm_num) (by norm_num) rcnf_unsat_68_41,
    rado3_lower 68 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
