import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_66_7 : (rcnf 66 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_66_7.lrat") (by native_decide)

/-- `R₃(66x + 7y = 7z) = 292843`. -/
theorem rado3_66_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 66 7 292843 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 66 7 (292843 - 1) c) := by
  have hN : N3 66 7 = 292843 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 66 7 (by norm_num) (by norm_num) rcnf_unsat_66_7,
    rado3_lower 66 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
