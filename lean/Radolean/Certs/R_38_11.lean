import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_38_11 : (rcnf 38 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_38_11.lrat") (by native_decide)

/-- `R₃(38x + 11y = 11z) = 57191`. -/
theorem rado3_38_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 38 11 57191 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 38 11 (57191 - 1) c) := by
  have hN : N3 38 11 = 57191 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 38 11 (by norm_num) (by norm_num) rcnf_unsat_38_11,
    rado3_lower 38 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
