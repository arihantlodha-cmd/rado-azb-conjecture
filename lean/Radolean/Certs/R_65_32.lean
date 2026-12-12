import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_32 : (rcnf 65 32).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_32.lrat") (by native_decide)

/-- `R₃(65x + 32y = 32z) = 283076`. -/
theorem rado3_65_32 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 32 283076 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 32 (283076 - 1) c) := by
  have hN : N3 65 32 = 283076 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 32 (by norm_num) (by norm_num) rcnf_unsat_65_32,
    rado3_lower 65 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
