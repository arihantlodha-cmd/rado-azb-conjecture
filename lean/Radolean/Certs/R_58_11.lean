import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_11 : (rcnf 58 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_11.lrat") (by native_decide)

/-- `R₃(58x + 11y = 11z) = 199811`. -/
theorem rado3_58_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 11 199811 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 11 (199811 - 1) c) := by
  have hN : N3 58 11 = 199811 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 11 (by norm_num) (by norm_num) rcnf_unsat_58_11,
    rado3_lower 58 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
