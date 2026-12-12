import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_38 : (rcnf 65 38).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_38.lrat") (by native_decide)

/-- `R₃(65x + 38y = 38z) = 283856`. -/
theorem rado3_65_38 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 38 283856 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 38 (283856 - 1) c) := by
  have hN : N3 65 38 = 283856 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 38 (by norm_num) (by norm_num) rcnf_unsat_65_38,
    rado3_lower 65 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
