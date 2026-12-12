import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_17_10 : (rcnf 17 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_17_10.lrat") (by native_decide)

/-- `R₃(17x + 10y = 10z) = 5560`. -/
theorem rado3_17_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 17 10 5560 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 17 10 (5560 - 1) c) := by
  have hN : N3 17 10 = 5560 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 17 10 (by norm_num) (by norm_num) rcnf_unsat_17_10,
    rado3_lower 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
