import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_13 : (rcnf 68 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_13.lrat") (by native_decide)

/-- `R₃(68x + 13y = 13z) = 320893`. -/
theorem rado3_68_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 13 320893 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 13 (320893 - 1) c) := by
  have hN : N3 68 13 = 320893 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 13 (by norm_num) (by norm_num) rcnf_unsat_68_13,
    rado3_lower 68 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
