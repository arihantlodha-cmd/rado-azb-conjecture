import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_38_17 : (rcnf 38 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_38_17.lrat") (by native_decide)

/-- `R₃(38x + 17y = 17z) = 57647`. -/
theorem rado3_38_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 38 17 57647 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 38 17 (57647 - 1) c) := by
  have hN : N3 38 17 = 57647 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 38 17 (by norm_num) (by norm_num) rcnf_unsat_38_17,
    rado3_lower 38 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
