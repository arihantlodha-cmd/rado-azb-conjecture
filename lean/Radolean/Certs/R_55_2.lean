import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_2 : (rcnf 55 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_2.lrat") (by native_decide)

/-- `R₃(55x + 2y = 2z) = 169676`. -/
theorem rado3_55_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 2 169676 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 2 (169676 - 1) c) := by
  have hN : N3 55 2 = 169676 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 2 (by norm_num) (by norm_num) rcnf_unsat_55_2,
    rado3_lower 55 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
