import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_9 : (rcnf 68 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_9.lrat") (by native_decide)

/-- `R₃(68x + 9y = 9z) = 320349`. -/
theorem rado3_68_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 9 320349 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 9 (320349 - 1) c) := by
  have hN : N3 68 9 = 320349 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 9 (by norm_num) (by norm_num) rcnf_unsat_68_9,
    rado3_lower 68 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
