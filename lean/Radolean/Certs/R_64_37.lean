import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_37 : (rcnf 64 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_37.lrat") (by native_decide)

/-- `R₃(64x + 37y = 37z) = 271041`. -/
theorem rado3_64_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 37 271041 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 37 (271041 - 1) c) := by
  have hN : N3 64 37 = 271041 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 37 (by norm_num) (by norm_num) rcnf_unsat_64_37,
    rado3_lower 64 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
