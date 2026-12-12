import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_37 : (rcnf 67 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_37.lrat") (by native_decide)

/-- `R₃(67x + 37y = 37z) = 310278`. -/
theorem rado3_67_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 37 310278 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 37 (310278 - 1) c) := by
  have hN : N3 67 37 = 310278 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 37 (by norm_num) (by norm_num) rcnf_unsat_67_37,
    rado3_lower 67 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
