import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_40_9 : (rcnf 40 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_40_9.lrat") (by native_decide)

/-- `R₃(40x + 9y = 9z) = 66361`. -/
theorem rado3_40_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 40 9 66361 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 40 9 (66361 - 1) c) := by
  have hN : N3 40 9 = 66361 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 40 9 (by norm_num) (by norm_num) rcnf_unsat_40_9,
    rado3_lower 40 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
