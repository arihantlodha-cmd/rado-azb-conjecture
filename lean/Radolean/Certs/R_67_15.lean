import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_15 : (rcnf 67 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_15.lrat") (by native_decide)

/-- `R₃(67x + 15y = 15z) = 307330`. -/
theorem rado3_67_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 15 307330 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 15 (307330 - 1) c) := by
  have hN : N3 67 15 = 307330 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 15 (by norm_num) (by norm_num) rcnf_unsat_67_15,
    rado3_lower 67 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
