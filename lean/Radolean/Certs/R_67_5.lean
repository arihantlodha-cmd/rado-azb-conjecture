import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_5 : (rcnf 67 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_5.lrat") (by native_decide)

/-- `R₃(67x + 5y = 5z) = 305990`. -/
theorem rado3_67_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 5 305990 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 5 (305990 - 1) c) := by
  have hN : N3 67 5 = 305990 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 5 (by norm_num) (by norm_num) rcnf_unsat_67_5,
    rado3_lower 67 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
