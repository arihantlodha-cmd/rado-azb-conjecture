import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_27 : (rcnf 64 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_27.lrat") (by native_decide)

/-- `R₃(64x + 27y = 27z) = 269761`. -/
theorem rado3_64_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 27 269761 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 27 (269761 - 1) c) := by
  have hN : N3 64 27 = 269761 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 27 (by norm_num) (by norm_num) rcnf_unsat_64_27,
    rado3_lower 64 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
