import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_15 : (rcnf 29 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_15.lrat") (by native_decide)

/-- `R₃(29x + 15y = 15z) = 26130`. -/
theorem rado3_29_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 15 26130 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 15 (26130 - 1) c) := by
  have hN : N3 29 15 = 26130 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 15 (by norm_num) (by norm_num) rcnf_unsat_29_15,
    rado3_lower 29 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
