import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_24 : (rcnf 65 24).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_24.lrat") (by native_decide)

/-- `R₃(65x + 24y = 24z) = 282036`. -/
theorem rado3_65_24 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 24 282036 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 24 (282036 - 1) c) := by
  have hN : N3 65 24 = 282036 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 24 (by norm_num) (by norm_num) rcnf_unsat_65_24,
    rado3_lower 65 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
