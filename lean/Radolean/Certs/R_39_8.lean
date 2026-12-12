import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_8 : (rcnf 39 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_8.lrat") (by native_decide)

/-- `R₃(39x + 8y = 8z) = 61504`. -/
theorem rado3_39_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 8 61504 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 8 (61504 - 1) c) := by
  have hN : N3 39 8 = 61504 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 8 (by norm_num) (by norm_num) rcnf_unsat_39_8,
    rado3_lower 39 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
