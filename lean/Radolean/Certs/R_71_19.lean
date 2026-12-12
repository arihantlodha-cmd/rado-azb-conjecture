import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_19 : (rcnf 71 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_19.lrat") (by native_decide)

/-- `R₃(71x + 19y = 19z) = 365722`. -/
theorem rado3_71_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 19 365722 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 19 (365722 - 1) c) := by
  have hN : N3 71 19 = 365722 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 19 (by norm_num) (by norm_num) rcnf_unsat_71_19,
    rado3_lower 71 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
