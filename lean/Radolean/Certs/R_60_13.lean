import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_60_13 : (rcnf 60 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_60_13.lrat") (by native_decide)

/-- `R₃(60x + 13y = 13z) = 221221`. -/
theorem rado3_60_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 60 13 221221 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 60 13 (221221 - 1) c) := by
  have hN : N3 60 13 = 221221 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 60 13 (by norm_num) (by norm_num) rcnf_unsat_60_13,
    rado3_lower 60 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
