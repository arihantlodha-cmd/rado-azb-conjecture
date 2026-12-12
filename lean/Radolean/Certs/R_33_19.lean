import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_19 : (rcnf 33 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_19.lrat") (by native_decide)

/-- `R₃(33x + 19y = 19z) = 38314`. -/
theorem rado3_33_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 19 38314 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 19 (38314 - 1) c) := by
  have hN : N3 33 19 = 38314 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 19 (by norm_num) (by norm_num) rcnf_unsat_33_19,
    rado3_lower 33 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
