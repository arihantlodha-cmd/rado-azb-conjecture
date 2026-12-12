import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_26 : (rcnf 61 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_26.lrat") (by native_decide)

/-- `R₃(61x + 26y = 26z) = 233936`. -/
theorem rado3_61_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 26 233936 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 26 (233936 - 1) c) := by
  have hN : N3 61 26 = 233936 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 26 (by norm_num) (by norm_num) rcnf_unsat_61_26,
    rado3_lower 61 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
