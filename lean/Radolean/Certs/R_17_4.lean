import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_17_4 : (rcnf 17 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_17_4.lrat") (by native_decide)

/-- `R₃(17x + 4y = 4z) = 5356`. -/
theorem rado3_17_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 17 4 5356 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 17 4 (5356 - 1) c) := by
  have hN : N3 17 4 = 5356 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 17 4 (by norm_num) (by norm_num) rcnf_unsat_17_4,
    rado3_lower 17 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
