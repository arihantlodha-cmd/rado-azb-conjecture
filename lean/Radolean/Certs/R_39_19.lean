import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_19 : (rcnf 39 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_19.lrat") (by native_decide)

/-- `R₃(39x + 19y = 19z) = 62362`. -/
theorem rado3_39_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 19 62362 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 19 (62362 - 1) c) := by
  have hN : N3 39 19 = 62362 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 19 (by norm_num) (by norm_num) rcnf_unsat_39_19,
    rado3_lower 39 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
