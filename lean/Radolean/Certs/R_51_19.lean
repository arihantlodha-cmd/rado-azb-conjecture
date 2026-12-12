import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_19 : (rcnf 51 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_19.lrat") (by native_decide)

/-- `R₃(51x + 19y = 19z) = 137242`. -/
theorem rado3_51_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 19 137242 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 19 (137242 - 1) c) := by
  have hN : N3 51 19 = 137242 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 19 (by norm_num) (by norm_num) rcnf_unsat_51_19,
    rado3_lower 51 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
