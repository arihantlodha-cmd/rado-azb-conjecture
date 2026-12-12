import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_19 : (rcnf 37 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_19.lrat") (by native_decide)

/-- `R₃(37x + 19y = 19z) = 53466`. -/
theorem rado3_37_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 19 53466 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 19 (53466 - 1) c) := by
  have hN : N3 37 19 = 53466 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 19 (by norm_num) (by norm_num) rcnf_unsat_37_19,
    rado3_lower 37 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
