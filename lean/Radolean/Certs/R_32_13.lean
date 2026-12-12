import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_32_13 : (rcnf 32 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_32_13.lrat") (by native_decide)

/-- `R₃(32x + 13y = 13z) = 34657`. -/
theorem rado3_32_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 32 13 34657 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 32 13 (34657 - 1) c) := by
  have hN : N3 32 13 = 34657 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 32 13 (by norm_num) (by norm_num) rcnf_unsat_32_13,
    rado3_lower 32 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
