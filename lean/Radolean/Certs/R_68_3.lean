import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_3 : (rcnf 68 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_3.lrat") (by native_decide)

/-- `R₃(68x + 3y = 3z) = 319533`. -/
theorem rado3_68_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 3 319533 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 3 (319533 - 1) c) := by
  have hN : N3 68 3 = 319533 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 3 (by norm_num) (by norm_num) rcnf_unsat_68_3,
    rado3_lower 68 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
