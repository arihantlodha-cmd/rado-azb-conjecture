import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_23 : (rcnf 62 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_23.lrat") (by native_decide)

/-- `R₃(62x + 23y = 23z) = 245087`. -/
theorem rado3_62_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 23 245087 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 23 (245087 - 1) c) := by
  have hN : N3 62 23 = 245087 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 23 (by norm_num) (by norm_num) rcnf_unsat_62_23,
    rado3_lower 62 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
