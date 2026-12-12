import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_26_7 : (rcnf 26 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_26_7.lrat") (by native_decide)

/-- `R₃(26x + 7y = 7z) = 18643`. -/
theorem rado3_26_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 26 7 18643 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 26 7 (18643 - 1) c) := by
  have hN : N3 26 7 = 18643 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 26 7 (by norm_num) (by norm_num) rcnf_unsat_26_7,
    rado3_lower 26 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
