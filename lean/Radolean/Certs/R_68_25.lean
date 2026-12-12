import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_25 : (rcnf 68 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_25.lrat") (by native_decide)

/-- `R₃(68x + 25y = 25z) = 322525`. -/
theorem rado3_68_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 25 322525 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 25 (322525 - 1) c) := by
  have hN : N3 68 25 = 322525 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 25 (by norm_num) (by norm_num) rcnf_unsat_68_25,
    rado3_lower 68 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
