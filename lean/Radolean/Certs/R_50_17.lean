import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_50_17 : (rcnf 50 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_50_17.lrat") (by native_decide)

/-- `R₃(50x + 17y = 17z) = 129251`. -/
theorem rado3_50_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 50 17 129251 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 50 17 (129251 - 1) c) := by
  have hN : N3 50 17 = 129251 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 50 17 (by norm_num) (by norm_num) rcnf_unsat_50_17,
    rado3_lower 50 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
