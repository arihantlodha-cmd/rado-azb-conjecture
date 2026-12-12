import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_19 : (rcnf 59 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_19.lrat") (by native_decide)

/-- `R₃(59x + 19y = 19z) = 211162`. -/
theorem rado3_59_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 19 211162 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 19 (211162 - 1) c) := by
  have hN : N3 59 19 = 211162 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 19 (by norm_num) (by norm_num) rcnf_unsat_59_19,
    rado3_lower 59 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
