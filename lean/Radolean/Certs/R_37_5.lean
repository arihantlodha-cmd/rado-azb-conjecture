import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_5 : (rcnf 37 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_5.lrat") (by native_decide)

/-- `R₃(37x + 5y = 5z) = 52430`. -/
theorem rado3_37_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 5 52430 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 5 (52430 - 1) c) := by
  have hN : N3 37 5 = 52430 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 5 (by norm_num) (by norm_num) rcnf_unsat_37_5,
    rado3_lower 37 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
