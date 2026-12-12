import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_21_5 : (rcnf 21 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_21_5.lrat") (by native_decide)

/-- `R₃(21x + 5y = 5z) = 9934`. -/
theorem rado3_21_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 21 5 9934 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 21 5 (9934 - 1) c) := by
  have hN : N3 21 5 = 9934 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 21 5 (by norm_num) (by norm_num) rcnf_unsat_21_5,
    rado3_lower 21 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
