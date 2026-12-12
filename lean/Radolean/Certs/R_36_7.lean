import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_36_7 : (rcnf 36 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_36_7.lrat") (by native_decide)

/-- `R₃(36x + 7y = 7z) = 48493`. -/
theorem rado3_36_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 36 7 48493 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 36 7 (48493 - 1) c) := by
  have hN : N3 36 7 = 48493 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 36 7 (by norm_num) (by norm_num) rcnf_unsat_36_7,
    rado3_lower 36 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
