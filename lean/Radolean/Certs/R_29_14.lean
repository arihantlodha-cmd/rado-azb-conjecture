import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_14 : (rcnf 29 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_14.lrat") (by native_decide)

/-- `R₃(29x + 14y = 14z) = 26072`. -/
theorem rado3_29_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 14 26072 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 14 (26072 - 1) c) := by
  have hN : N3 29 14 = 26072 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 14 (by norm_num) (by norm_num) rcnf_unsat_29_14,
    rado3_lower 29 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
