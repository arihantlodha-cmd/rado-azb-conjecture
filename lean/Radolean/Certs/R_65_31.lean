import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_31 : (rcnf 65 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_31.lrat") (by native_decide)

/-- `R₃(65x + 31y = 31z) = 282946`. -/
theorem rado3_65_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 31 282946 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 31 (282946 - 1) c) := by
  have hN : N3 65 31 = 282946 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 31 (by norm_num) (by norm_num) rcnf_unsat_65_31,
    rado3_lower 65 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
