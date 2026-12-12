import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_17 : (rcnf 58 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_17.lrat") (by native_decide)

/-- `R₃(58x + 17y = 17z) = 200507`. -/
theorem rado3_58_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 17 200507 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 17 (200507 - 1) c) := by
  have hN : N3 58 17 = 200507 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 17 (by norm_num) (by norm_num) rcnf_unsat_58_17,
    rado3_lower 58 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
