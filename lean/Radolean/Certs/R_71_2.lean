import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_2 : (rcnf 71 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_2.lrat") (by native_decide)

/-- `R₃(71x + 2y = 2z) = 363308`. -/
theorem rado3_71_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 2 363308 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 2 (363308 - 1) c) := by
  have hN : N3 71 2 = 363308 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 2 (by norm_num) (by norm_num) rcnf_unsat_71_2,
    rado3_lower 71 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
