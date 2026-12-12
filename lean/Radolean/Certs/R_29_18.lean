import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_18 : (rcnf 29 18).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_18.lrat") (by native_decide)

/-- `R₃(29x + 18y = 18z) = 26304`. -/
theorem rado3_29_18 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 18 26304 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 18 (26304 - 1) c) := by
  have hN : N3 29 18 = 26304 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 18 (by norm_num) (by norm_num) rcnf_unsat_29_18,
    rado3_lower 29 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
