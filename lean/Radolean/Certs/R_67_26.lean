import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_26 : (rcnf 67 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_26.lrat") (by native_decide)

/-- `R₃(67x + 26y = 26z) = 308804`. -/
theorem rado3_67_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 26 308804 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 26 (308804 - 1) c) := by
  have hN : N3 67 26 = 308804 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 26 (by norm_num) (by norm_num) rcnf_unsat_67_26,
    rado3_lower 67 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
