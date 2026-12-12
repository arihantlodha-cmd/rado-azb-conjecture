import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_29 : (rcnf 65 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_29.lrat") (by native_decide)

/-- `R₃(65x + 29y = 29z) = 282686`. -/
theorem rado3_65_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 29 282686 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 29 (282686 - 1) c) := by
  have hN : N3 65 29 = 282686 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 29 (by norm_num) (by norm_num) rcnf_unsat_65_29,
    rado3_lower 65 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
