import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_23 : (rcnf 55 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_23.lrat") (by native_decide)

/-- `R₃(55x + 23y = 23z) = 171986`. -/
theorem rado3_55_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 23 171986 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 23 (171986 - 1) c) := by
  have hN : N3 55 23 = 171986 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 23 (by norm_num) (by norm_num) rcnf_unsat_55_23,
    rado3_lower 55 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
