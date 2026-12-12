import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_21_10 : (rcnf 21 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_21_10.lrat") (by native_decide)

/-- `R₃(21x + 10y = 10z) = 10144`. -/
theorem rado3_21_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 21 10 10144 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 21 10 (10144 - 1) c) := by
  have hN : N3 21 10 = 10144 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 21 10 (by norm_num) (by norm_num) rcnf_unsat_21_10,
    rado3_lower 21 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
