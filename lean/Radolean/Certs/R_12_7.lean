import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_12_7 : (rcnf 12 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_12_7.lrat") (by native_decide)

/-- `R₃(12x + 7y = 7z) = 2053`. -/
theorem rado3_12_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 12 7 2053 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 12 7 (2053 - 1) c) := by
  have hN : N3 12 7 = 2053 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 12 7 (by norm_num) (by norm_num) rcnf_unsat_12_7,
    rado3_lower 12 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
