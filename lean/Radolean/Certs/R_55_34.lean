import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_34 : (rcnf 55 34).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_34.lrat") (by native_decide)

/-- `R₃(55x + 34y = 34z) = 173196`. -/
theorem rado3_55_34 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 34 173196 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 34 (173196 - 1) c) := by
  have hN : N3 55 34 = 173196 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 34 (by norm_num) (by norm_num) rcnf_unsat_55_34,
    rado3_lower 55 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
