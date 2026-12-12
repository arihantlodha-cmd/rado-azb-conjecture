import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_25 : (rcnf 52 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_25.lrat") (by native_decide)

/-- `R₃(52x + 25y = 25z) = 145965`. -/
theorem rado3_52_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 25 145965 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 25 (145965 - 1) c) := by
  have hN : N3 52 25 = 145965 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 25 (by norm_num) (by norm_num) rcnf_unsat_52_25,
    rado3_lower 52 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
