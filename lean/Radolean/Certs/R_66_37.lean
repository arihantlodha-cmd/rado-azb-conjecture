import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_66_37 : (rcnf 66 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_66_37.lrat") (by native_decide)

/-- `R₃(66x + 37y = 37z) = 296803`. -/
theorem rado3_66_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 66 37 296803 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 66 37 (296803 - 1) c) := by
  have hN : N3 66 37 = 296803 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 66 37 (by norm_num) (by norm_num) rcnf_unsat_66_37,
    rado3_lower 66 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
