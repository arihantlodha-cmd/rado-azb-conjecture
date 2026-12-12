import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_20 : (rcnf 51 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_20.lrat") (by native_decide)

/-- `R₃(51x + 20y = 20z) = 137344`. -/
theorem rado3_51_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 20 137344 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 20 (137344 - 1) c) := by
  have hN : N3 51 20 = 137344 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 20 (by norm_num) (by norm_num) rcnf_unsat_51_20,
    rado3_lower 51 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
