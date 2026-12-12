import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_25 : (rcnf 49 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_25.lrat") (by native_decide)

/-- `R₃(49x + 25y = 25z) = 122550`. -/
theorem rado3_49_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 25 122550 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 25 (122550 - 1) c) := by
  have hN : N3 49 25 = 122550 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 25 (by norm_num) (by norm_num) rcnf_unsat_49_25,
    rado3_lower 49 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
