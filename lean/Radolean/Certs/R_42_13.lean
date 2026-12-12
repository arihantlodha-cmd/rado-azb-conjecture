import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_42_13 : (rcnf 42 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_42_13.lrat") (by native_decide)

/-- `R₃(42x + 13y = 13z) = 76987`. -/
theorem rado3_42_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 42 13 76987 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 42 13 (76987 - 1) c) := by
  have hN : N3 42 13 = 76987 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 42 13 (by norm_num) (by norm_num) rcnf_unsat_42_13,
    rado3_lower 42 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
