import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_25_14 : (rcnf 25 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_25_14.lrat") (by native_decide)

/-- `R₃(25x + 14y = 14z) = 16976`. -/
theorem rado3_25_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 25 14 16976 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 25 14 (16976 - 1) c) := by
  have hN : N3 25 14 = 16976 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 25 14 (by norm_num) (by norm_num) rcnf_unsat_25_14,
    rado3_lower 25 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
