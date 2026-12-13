import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_19 : (rcnf 72 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_19.lrat") (by native_decide)

/-- `R₃(72x + 19y = 19z) = 381241`. -/
theorem rado3_72_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 19 381241 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 19 (381241 - 1) c) := by
  have hN : N3 72 19 = 381241 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 19 (by norm_num) (by norm_num) rcnf_unsat_72_19,
    rado3_lower 72 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
