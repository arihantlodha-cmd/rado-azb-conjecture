import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_33 : (rcnf 56 33).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_33.lrat") (by native_decide)

/-- `R₃(56x + 33y = 33z) = 182505`. -/
theorem rado3_56_33 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 33 182505 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 33 (182505 - 1) c) := by
  have hN : N3 56 33 = 182505 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 33 (by norm_num) (by norm_num) rcnf_unsat_56_33,
    rado3_lower 56 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
