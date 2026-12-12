import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_19_5 : (rcnf 19 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_19_5.lrat") (by native_decide)

/-- `R₃(19x + 5y = 5z) = 7430`. -/
theorem rado3_19_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 19 5 7430 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 19 5 (7430 - 1) c) := by
  have hN : N3 19 5 = 7430 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 19 5 (by norm_num) (by norm_num) rcnf_unsat_19_5,
    rado3_lower 19 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
