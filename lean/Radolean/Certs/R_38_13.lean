import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_38_13 : (rcnf 38 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_38_13.lrat") (by native_decide)

/-- `R₃(38x + 13y = 13z) = 57343`. -/
theorem rado3_38_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 38 13 57343 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 38 13 (57343 - 1) c) := by
  have hN : N3 38 13 = 57343 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 38 13 (by norm_num) (by norm_num) rcnf_unsat_38_13,
    rado3_lower 38 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
