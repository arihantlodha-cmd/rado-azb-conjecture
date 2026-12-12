import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_60_17 : (rcnf 60 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_60_17.lrat") (by native_decide)

/-- `R₃(60x + 17y = 17z) = 221701`. -/
theorem rado3_60_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 60 17 221701 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 60 17 (221701 - 1) c) := by
  have hN : N3 60 17 = 221701 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 60 17 (by norm_num) (by norm_num) rcnf_unsat_60_17,
    rado3_lower 60 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
