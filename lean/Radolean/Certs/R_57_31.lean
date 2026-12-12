import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_31 : (rcnf 57 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_31.lrat") (by native_decide)

/-- `R₃(57x + 31y = 31z) = 192034`. -/
theorem rado3_57_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 31 192034 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 31 (192034 - 1) c) := by
  have hN : N3 57 31 = 192034 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 31 (by norm_num) (by norm_num) rcnf_unsat_57_31,
    rado3_lower 57 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
