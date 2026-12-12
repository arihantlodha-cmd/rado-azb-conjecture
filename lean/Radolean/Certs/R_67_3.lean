import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_3 : (rcnf 67 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_3.lrat") (by native_decide)

/-- `R₃(67x + 3y = 3z) = 305722`. -/
theorem rado3_67_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 3 305722 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 3 (305722 - 1) c) := by
  have hN : N3 67 3 = 305722 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 3 (by norm_num) (by norm_num) rcnf_unsat_67_3,
    rado3_lower 67 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
