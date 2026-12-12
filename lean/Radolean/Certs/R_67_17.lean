import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_17 : (rcnf 67 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_17.lrat") (by native_decide)

/-- `R₃(67x + 17y = 17z) = 307598`. -/
theorem rado3_67_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 17 307598 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 17 (307598 - 1) c) := by
  have hN : N3 67 17 = 307598 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 17 (by norm_num) (by norm_num) rcnf_unsat_67_17,
    rado3_lower 67 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
