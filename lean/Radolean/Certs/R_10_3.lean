import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_10_3 : (rcnf 10 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_10_3.lrat") (by native_decide)

/-- `R₃(10x + 3y = 3z) = 1171`. -/
theorem rado3_10_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 10 3 1171 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 10 3 (1171 - 1) c) := by
  have hN : N3 10 3 = 1171 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 10 3 (by norm_num) (by norm_num) rcnf_unsat_10_3,
    rado3_lower 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
