import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_19_3 : (rcnf 19 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_19_3.lrat") (by native_decide)

/-- `R₃(19x + 3y = 3z) = 7354`. -/
theorem rado3_19_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 19 3 7354 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 19 3 (7354 - 1) c) := by
  have hN : N3 19 3 = 7354 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 19 3 (by norm_num) (by norm_num) rcnf_unsat_19_3,
    rado3_lower 19 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
