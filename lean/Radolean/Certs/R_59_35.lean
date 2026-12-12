import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_35 : (rcnf 59 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_35.lrat") (by native_decide)

/-- `R₃(59x + 35y = 35z) = 213050`. -/
theorem rado3_59_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 35 213050 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 35 (213050 - 1) c) := by
  have hN : N3 59 35 = 213050 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 35 (by norm_num) (by norm_num) rcnf_unsat_59_35,
    rado3_lower 59 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
