import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_42 : (rcnf 67 42).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_42.lrat") (by native_decide)

/-- `R₃(67x + 42y = 42z) = 310948`. -/
theorem rado3_67_42 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 42 310948 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 42 (310948 - 1) c) := by
  have hN : N3 67 42 = 310948 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 42 (by norm_num) (by norm_num) rcnf_unsat_67_42,
    rado3_lower 67 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
