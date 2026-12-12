import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_19_10 : (rcnf 19 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_19_10.lrat") (by native_decide)

/-- `R₃(19x + 10y = 10z) = 7620`. -/
theorem rado3_19_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 19 10 7620 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 19 10 (7620 - 1) c) := by
  have hN : N3 19 10 = 7620 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 19 10 (by norm_num) (by norm_num) rcnf_unsat_19_10,
    rado3_lower 19 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
