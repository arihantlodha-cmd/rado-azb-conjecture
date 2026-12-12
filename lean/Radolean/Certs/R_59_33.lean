import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_33 : (rcnf 59 33).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_33.lrat") (by native_decide)

/-- `R₃(59x + 33y = 33z) = 212814`. -/
theorem rado3_59_33 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 33 212814 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 33 (212814 - 1) c) := by
  have hN : N3 59 33 = 212814 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 33 (by norm_num) (by norm_num) rcnf_unsat_59_33,
    rado3_lower 59 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
