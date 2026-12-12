import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_7_5 : (rcnf 7 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_7_5.lrat") (by native_decide)

/-- `R₃(7x + 5y = 5z) = 470`. -/
theorem rado3_7_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 7 5 470 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 7 5 (470 - 1) c) := by
  have hN : N3 7 5 = 470 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 7 5 (by norm_num) (by norm_num) rcnf_unsat_7_5,
    rado3_lower 7 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
