import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_14 : (rcnf 33 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_14.lrat") (by native_decide)

/-- `R₃(33x + 14y = 14z) = 37984`. -/
theorem rado3_33_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 14 37984 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 14 (37984 - 1) c) := by
  have hN : N3 33 14 = 37984 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 14 (by norm_num) (by norm_num) rcnf_unsat_33_14,
    rado3_lower 33 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
