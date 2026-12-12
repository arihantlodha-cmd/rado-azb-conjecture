import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_37 : (rcnf 65 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_37.lrat") (by native_decide)

/-- `R₃(65x + 37y = 37z) = 283726`. -/
theorem rado3_65_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 37 283726 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 37 (283726 - 1) c) := by
  have hN : N3 65 37 = 283726 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 37 (by norm_num) (by norm_num) rcnf_unsat_65_37,
    rado3_lower 65 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
