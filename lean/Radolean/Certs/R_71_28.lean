import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_28 : (rcnf 71 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_28.lrat") (by native_decide)

/-- `R₃(71x + 28y = 28z) = 367000`. -/
theorem rado3_71_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 28 367000 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 28 (367000 - 1) c) := by
  have hN : N3 71 28 = 367000 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 28 (by norm_num) (by norm_num) rcnf_unsat_71_28,
    rado3_lower 71 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
