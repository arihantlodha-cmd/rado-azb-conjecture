import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_18 : (rcnf 65 18).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_18.lrat") (by native_decide)

/-- `R₃(65x + 18y = 18z) = 281256`. -/
theorem rado3_65_18 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 18 281256 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 18 (281256 - 1) c) := by
  have hN : N3 65 18 = 281256 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 18 (by norm_num) (by norm_num) rcnf_unsat_65_18,
    rado3_lower 65 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
