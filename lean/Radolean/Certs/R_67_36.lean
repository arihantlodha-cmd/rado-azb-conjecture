import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_36 : (rcnf 67 36).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_36.lrat") (by native_decide)

/-- `R₃(67x + 36y = 36z) = 310144`. -/
theorem rado3_67_36 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 36 310144 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 36 (310144 - 1) c) := by
  have hN : N3 67 36 = 310144 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 36 (by norm_num) (by norm_num) rcnf_unsat_67_36,
    rado3_lower 67 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
