import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_6 : (rcnf 37 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_6.lrat") (by native_decide)

/-- `R₃(37x + 6y = 6z) = 52504`. -/
theorem rado3_37_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 6 52504 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 6 (52504 - 1) c) := by
  have hN : N3 37 6 = 52504 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 6 (by norm_num) (by norm_num) rcnf_unsat_37_6,
    rado3_lower 37 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
