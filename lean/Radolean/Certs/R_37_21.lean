import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_21 : (rcnf 37 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_21.lrat") (by native_decide)

/-- `R₃(37x + 21y = 21z) = 53614`. -/
theorem rado3_37_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 21 53614 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 21 (53614 - 1) c) := by
  have hN : N3 37 21 = 53614 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 21 (by norm_num) (by norm_num) rcnf_unsat_37_21,
    rado3_lower 37 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
