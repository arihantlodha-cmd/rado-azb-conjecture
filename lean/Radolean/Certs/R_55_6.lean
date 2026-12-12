import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_6 : (rcnf 55 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_6.lrat") (by native_decide)

/-- `R₃(55x + 6y = 6z) = 170116`. -/
theorem rado3_55_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 6 170116 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 6 (170116 - 1) c) := by
  have hN : N3 55 6 = 170116 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 6 (by norm_num) (by norm_num) rcnf_unsat_55_6,
    rado3_lower 55 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
