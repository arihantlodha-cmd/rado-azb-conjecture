import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_32 : (rcnf 51 32).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_32.lrat") (by native_decide)

/-- `R₃(51x + 32y = 32z) = 138568`. -/
theorem rado3_51_32 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 32 138568 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 32 (138568 - 1) c) := by
  have hN : N3 51 32 = 138568 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 32 (by norm_num) (by norm_num) rcnf_unsat_51_32,
    rado3_lower 51 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
