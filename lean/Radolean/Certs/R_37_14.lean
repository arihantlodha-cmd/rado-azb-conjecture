import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_14 : (rcnf 37 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_14.lrat") (by native_decide)

/-- `R₃(37x + 14y = 14z) = 53096`. -/
theorem rado3_37_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 14 53096 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 14 (53096 - 1) c) := by
  have hN : N3 37 14 = 53096 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 14 (by norm_num) (by norm_num) rcnf_unsat_37_14,
    rado3_lower 37 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
