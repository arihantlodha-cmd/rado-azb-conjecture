import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_34 : (rcnf 71 34).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_34.lrat") (by native_decide)

/-- `R₃(71x + 34y = 34z) = 367852`. -/
theorem rado3_71_34 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 34 367852 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 34 (367852 - 1) c) := by
  have hN : N3 71 34 = 367852 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 34 (by norm_num) (by norm_num) rcnf_unsat_71_34,
    rado3_lower 71 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
