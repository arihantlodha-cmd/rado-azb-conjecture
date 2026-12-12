import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_4 : (rcnf 55 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_4.lrat") (by native_decide)

/-- `R₃(55x + 4y = 4z) = 169896`. -/
theorem rado3_55_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 4 169896 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 4 (169896 - 1) c) := by
  have hN : N3 55 4 = 169896 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 4 (by norm_num) (by norm_num) rcnf_unsat_55_4,
    rado3_lower 55 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
