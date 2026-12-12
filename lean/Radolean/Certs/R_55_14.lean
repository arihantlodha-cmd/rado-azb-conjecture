import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_14 : (rcnf 55 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_14.lrat") (by native_decide)

/-- `R₃(55x + 14y = 14z) = 170996`. -/
theorem rado3_55_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 14 170996 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 14 (170996 - 1) c) := by
  have hN : N3 55 14 = 170996 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 14 (by norm_num) (by norm_num) rcnf_unsat_55_14,
    rado3_lower 55 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
