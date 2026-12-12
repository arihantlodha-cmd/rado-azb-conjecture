import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_27 : (rcnf 61 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_27.lrat") (by native_decide)

/-- `R₃(61x + 27y = 27z) = 234058`. -/
theorem rado3_61_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 27 234058 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 27 (234058 - 1) c) := by
  have hN : N3 61 27 = 234058 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 27 (by norm_num) (by norm_num) rcnf_unsat_61_27,
    rado3_lower 61 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
