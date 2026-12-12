import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_23 : (rcnf 39 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_23.lrat") (by native_decide)

/-- `R₃(39x + 23y = 23z) = 62674`. -/
theorem rado3_39_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 23 62674 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 23 (62674 - 1) c) := by
  have hN : N3 39 23 = 62674 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 23 (by norm_num) (by norm_num) rcnf_unsat_39_23,
    rado3_lower 39 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
