import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_32_5 : (rcnf 32 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_32_5.lrat") (by native_decide)

/-- `R₃(32x + 5y = 5z) = 34145`. -/
theorem rado3_32_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 32 5 34145 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 32 5 (34145 - 1) c) := by
  have hN : N3 32 5 = 34145 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 32 5 (by norm_num) (by norm_num) rcnf_unsat_32_5,
    rado3_lower 32 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
