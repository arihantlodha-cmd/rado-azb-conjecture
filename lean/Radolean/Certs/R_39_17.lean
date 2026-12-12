import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_17 : (rcnf 39 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_17.lrat") (by native_decide)

/-- `R₃(39x + 17y = 17z) = 62206`. -/
theorem rado3_39_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 17 62206 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 17 (62206 - 1) c) := by
  have hN : N3 39 17 = 62206 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 17 (by norm_num) (by norm_num) rcnf_unsat_39_17,
    rado3_lower 39 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
