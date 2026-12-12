import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_32 : (rcnf 67 32).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_32.lrat") (by native_decide)

/-- `R₃(67x + 32y = 32z) = 309608`. -/
theorem rado3_67_32 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 32 309608 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 32 (309608 - 1) c) := by
  have hN : N3 67 32 = 309608 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 32 (by norm_num) (by norm_num) rcnf_unsat_67_32,
    rado3_lower 67 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
