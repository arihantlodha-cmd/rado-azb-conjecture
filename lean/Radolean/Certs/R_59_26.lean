import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_26 : (rcnf 59 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_26.lrat") (by native_decide)

/-- `R₃(59x + 26y = 26z) = 211988`. -/
theorem rado3_59_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 26 211988 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 26 (211988 - 1) c) := by
  have hN : N3 59 26 = 211988 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 26 (by norm_num) (by norm_num) rcnf_unsat_59_26,
    rado3_lower 59 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
