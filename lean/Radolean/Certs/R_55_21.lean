import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_21 : (rcnf 55 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_21.lrat") (by native_decide)

/-- `R₃(55x + 21y = 21z) = 171766`. -/
theorem rado3_55_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 21 171766 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 21 (171766 - 1) c) := by
  have hN : N3 55 21 = 171766 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 21 (by norm_num) (by norm_num) rcnf_unsat_55_21,
    rado3_lower 55 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
