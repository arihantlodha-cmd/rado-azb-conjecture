import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_11_2 : (rcnf 11 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_11_2.lrat") (by native_decide)

/-- `R₃(11x + 2y = 2z) = 1508`. -/
theorem rado3_11_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 11 2 1508 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 11 2 (1508 - 1) c) := by
  have hN : N3 11 2 = 1508 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 11 2 (by norm_num) (by norm_num) rcnf_unsat_11_2,
    rado3_lower 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
