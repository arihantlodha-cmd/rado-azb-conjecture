import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_3 : (rcnf 71 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_3.lrat") (by native_decide)

/-- `R₃(71x + 3y = 3z) = 363450`. -/
theorem rado3_71_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 3 363450 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 3 (363450 - 1) c) := by
  have hN : N3 71 3 = 363450 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 3 (by norm_num) (by norm_num) rcnf_unsat_71_3,
    rado3_lower 71 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
