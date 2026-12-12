import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_19 : (rcnf 52 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_19.lrat") (by native_decide)

/-- `R₃(52x + 19y = 19z) = 145341`. -/
theorem rado3_52_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 19 145341 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 19 (145341 - 1) c) := by
  have hN : N3 52 19 = 145341 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 19 (by norm_num) (by norm_num) rcnf_unsat_52_19,
    rado3_lower 52 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
