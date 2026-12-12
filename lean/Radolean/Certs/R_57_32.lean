import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_32 : (rcnf 57 32).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_32.lrat") (by native_decide)

/-- `R₃(57x + 32y = 32z) = 192148`. -/
theorem rado3_57_32 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 32 192148 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 32 (192148 - 1) c) := by
  have hN : N3 57 32 = 192148 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 32 (by norm_num) (by norm_num) rcnf_unsat_57_32,
    rado3_lower 57 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
