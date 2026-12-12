import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_25_3 : (rcnf 25 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_25_3.lrat") (by native_decide)

/-- `R₃(25x + 3y = 3z) = 16426`. -/
theorem rado3_25_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 25 3 16426 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 25 3 (16426 - 1) c) := by
  have hN : N3 25 3 = 16426 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 25 3 (by norm_num) (by norm_num) rcnf_unsat_25_3,
    rado3_lower 25 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
