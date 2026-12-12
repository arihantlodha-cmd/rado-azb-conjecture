import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_23_8 : (rcnf 23 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_23_8.lrat") (by native_decide)

/-- `R₃(23x + 8y = 8z) = 13088`. -/
theorem rado3_23_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 23 8 13088 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 23 8 (13088 - 1) c) := by
  have hN : N3 23 8 = 13088 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 23 8 (by norm_num) (by norm_num) rcnf_unsat_23_8,
    rado3_lower 23 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
