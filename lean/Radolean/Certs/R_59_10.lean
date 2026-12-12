import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_10 : (rcnf 59 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_10.lrat") (by native_decide)

/-- `R₃(59x + 10y = 10z) = 210100`. -/
theorem rado3_59_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 10 210100 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 10 (210100 - 1) c) := by
  have hN : N3 59 10 = 210100 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 10 (by norm_num) (by norm_num) rcnf_unsat_59_10,
    rado3_lower 59 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
