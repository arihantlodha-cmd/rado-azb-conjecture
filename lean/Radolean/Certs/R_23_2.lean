import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_23_2 : (rcnf 23 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_23_2.lrat") (by native_decide)

/-- `R₃(23x + 2y = 2z) = 12812`. -/
theorem rado3_23_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 23 2 12812 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 23 2 (12812 - 1) c) := by
  have hN : N3 23 2 = 12812 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 23 2 (by norm_num) (by norm_num) rcnf_unsat_23_2,
    rado3_lower 23 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
