import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_44_23 : (rcnf 44 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_44_23.lrat") (by native_decide)

/-- `R₃(44x + 23y = 23z) = 89189`. -/
theorem rado3_44_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 44 23 89189 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 44 23 (89189 - 1) c) := by
  have hN : N3 44 23 = 89189 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 44 23 (by norm_num) (by norm_num) rcnf_unsat_44_23,
    rado3_lower 44 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
