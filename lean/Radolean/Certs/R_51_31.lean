import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_31 : (rcnf 51 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_31.lrat") (by native_decide)

/-- `R₃(51x + 31y = 31z) = 138466`. -/
theorem rado3_51_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 31 138466 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 31 (138466 - 1) c) := by
  have hN : N3 51 31 = 138466 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 31 (by norm_num) (by norm_num) rcnf_unsat_51_31,
    rado3_lower 51 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
