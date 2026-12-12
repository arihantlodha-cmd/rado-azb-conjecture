import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_31 : (rcnf 55 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_31.lrat") (by native_decide)

/-- `R₃(55x + 31y = 31z) = 172866`. -/
theorem rado3_55_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 31 172866 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 31 (172866 - 1) c) := by
  have hN : N3 55 31 = 172866 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 31 (by norm_num) (by norm_num) rcnf_unsat_55_31,
    rado3_lower 55 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
