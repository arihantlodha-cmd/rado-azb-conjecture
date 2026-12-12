import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_13 : (rcnf 41 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_13.lrat") (by native_decide)

/-- `R₃(41x + 13y = 13z) = 71710`. -/
theorem rado3_41_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 13 71710 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 13 (71710 - 1) c) := by
  have hN : N3 41 13 = 71710 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 13 (by norm_num) (by norm_num) rcnf_unsat_41_13,
    rado3_lower 41 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
