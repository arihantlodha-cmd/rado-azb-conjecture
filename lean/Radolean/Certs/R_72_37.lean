import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_37 : (rcnf 72 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_37.lrat") (by native_decide)

/-- `R₃(72x + 37y = 37z) = 383833`. -/
theorem rado3_72_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 37 383833 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 37 (383833 - 1) c) := by
  have hN : N3 72 37 = 383833 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 37 (by norm_num) (by norm_num) rcnf_unsat_72_37,
    rado3_lower 72 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
