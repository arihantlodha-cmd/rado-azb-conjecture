import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_11_4 : (rcnf 11 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_11_4.lrat") (by native_decide)

/-- `R₃(11x + 4y = 4z) = 1552`. -/
theorem rado3_11_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 11 4 1552 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 11 4 (1552 - 1) c) := by
  have hN : N3 11 4 = 1552 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 11 4 (by norm_num) (by norm_num) rcnf_unsat_11_4,
    rado3_lower 11 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
