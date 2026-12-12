import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_9 : (rcnf 62 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_9.lrat") (by native_decide)

/-- `R₃(62x + 9y = 9z) = 243351`. -/
theorem rado3_62_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 9 243351 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 9 (243351 - 1) c) := by
  have hN : N3 62 9 = 243351 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 9 (by norm_num) (by norm_num) rcnf_unsat_62_9,
    rado3_lower 62 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
