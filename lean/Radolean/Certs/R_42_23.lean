import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_42_23 : (rcnf 42 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_42_23.lrat") (by native_decide)

/-- `R₃(42x + 23y = 23z) = 77827`. -/
theorem rado3_42_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 42 23 77827 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 42 23 (77827 - 1) c) := by
  have hN : N3 42 23 = 77827 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 42 23 (by norm_num) (by norm_num) rcnf_unsat_42_23,
    rado3_lower 42 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
