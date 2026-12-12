import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_42 : (rcnf 71 42).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_42.lrat") (by native_decide)

/-- `R₃(71x + 42y = 42z) = 368988`. -/
theorem rado3_71_42 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 42 368988 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 42 (368988 - 1) c) := by
  have hN : N3 71 42 = 368988 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 42 (by norm_num) (by norm_num) rcnf_unsat_71_42,
    rado3_lower 71 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
