import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_16 : (rcnf 37 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_16.lrat") (by native_decide)

/-- `R₃(37x + 16y = 16z) = 53244`. -/
theorem rado3_37_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 16 53244 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 16 (53244 - 1) c) := by
  have hN : N3 37 16 = 53244 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 16 (by norm_num) (by norm_num) rcnf_unsat_37_16,
    rado3_lower 37 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
