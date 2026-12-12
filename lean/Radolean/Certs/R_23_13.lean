import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_23_13 : (rcnf 23 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_23_13.lrat") (by native_decide)

/-- `R₃(23x + 13y = 13z) = 13318`. -/
theorem rado3_23_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 23 13 13318 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 23 13 (13318 - 1) c) := by
  have hN : N3 23 13 = 13318 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 23 13 (by norm_num) (by norm_num) rcnf_unsat_23_13,
    rado3_lower 23 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
