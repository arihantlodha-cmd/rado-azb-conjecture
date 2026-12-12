import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_11 : (rcnf 65 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_11.lrat") (by native_decide)

/-- `R₃(65x + 11y = 11z) = 280346`. -/
theorem rado3_65_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 11 280346 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 11 (280346 - 1) c) := by
  have hN : N3 65 11 = 280346 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 11 (by norm_num) (by norm_num) rcnf_unsat_65_11,
    rado3_lower 65 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
