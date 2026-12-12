import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_29 : (rcnf 61 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_29.lrat") (by native_decide)

/-- `R₃(61x + 29y = 29z) = 234302`. -/
theorem rado3_61_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 29 234302 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 29 (234302 - 1) c) := by
  have hN : N3 61 29 = 234302 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 29 (by norm_num) (by norm_num) rcnf_unsat_61_29,
    rado3_lower 61 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
