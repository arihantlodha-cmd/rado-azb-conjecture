import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_10 : (rcnf 51 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_10.lrat") (by native_decide)

/-- `R₃(51x + 10y = 10z) = 136324`. -/
theorem rado3_51_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 10 136324 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 10 (136324 - 1) c) := by
  have hN : N3 51 10 = 136324 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 10 (by norm_num) (by norm_num) rcnf_unsat_51_10,
    rado3_lower 51 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
