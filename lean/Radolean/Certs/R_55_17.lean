import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_17 : (rcnf 55 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_17.lrat") (by native_decide)

/-- `R₃(55x + 17y = 17z) = 171326`. -/
theorem rado3_55_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 17 171326 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 17 (171326 - 1) c) := by
  have hN : N3 55 17 = 171326 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 17 (by norm_num) (by norm_num) rcnf_unsat_55_17,
    rado3_lower 55 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
