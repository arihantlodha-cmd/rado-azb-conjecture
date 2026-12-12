import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_60_19 : (rcnf 60 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_60_19.lrat") (by native_decide)

/-- `R₃(60x + 19y = 19z) = 221941`. -/
theorem rado3_60_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 60 19 221941 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 60 19 (221941 - 1) c) := by
  have hN : N3 60 19 = 221941 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 60 19 (by norm_num) (by norm_num) rcnf_unsat_60_19,
    rado3_lower 60 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
