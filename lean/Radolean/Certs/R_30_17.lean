import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_30_17 : (rcnf 30 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_30_17.lrat") (by native_decide)

/-- `R₃(30x + 17y = 17z) = 28951`. -/
theorem rado3_30_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 30 17 28951 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 30 17 (28951 - 1) c) := by
  have hN : N3 30 17 = 28951 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 30 17 (by norm_num) (by norm_num) rcnf_unsat_30_17,
    rado3_lower 30 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
