import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_28 : (rcnf 51 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_28.lrat") (by native_decide)

/-- `R₃(51x + 28y = 28z) = 138160`. -/
theorem rado3_51_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 28 138160 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 28 (138160 - 1) c) := by
  have hN : N3 51 28 = 138160 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 28 (by norm_num) (by norm_num) rcnf_unsat_51_28,
    rado3_lower 51 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
