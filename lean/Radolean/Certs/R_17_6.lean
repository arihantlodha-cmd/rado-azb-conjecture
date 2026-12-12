import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_17_6 : (rcnf 17 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_17_6.lrat") (by native_decide)

/-- `R₃(17x + 6y = 6z) = 5424`. -/
theorem rado3_17_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 17 6 5424 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 17 6 (5424 - 1) c) := by
  have hN : N3 17 6 = 5424 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 17 6 (by norm_num) (by norm_num) rcnf_unsat_17_6,
    rado3_lower 17 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
