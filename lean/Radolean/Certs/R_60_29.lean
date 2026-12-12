import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_60_29 : (rcnf 60 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_60_29.lrat") (by native_decide)

/-- `R₃(60x + 29y = 29z) = 223141`. -/
theorem rado3_60_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 60 29 223141 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 60 29 (223141 - 1) c) := by
  have hN : N3 60 29 = 223141 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 60 29 (by norm_num) (by norm_num) rcnf_unsat_60_29,
    rado3_lower 60 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
