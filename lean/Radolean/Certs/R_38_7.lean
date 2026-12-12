import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_38_7 : (rcnf 38 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_38_7.lrat") (by native_decide)

/-- `R₃(38x + 7y = 7z) = 56887`. -/
theorem rado3_38_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 38 7 56887 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 38 7 (56887 - 1) c) := by
  have hN : N3 38 7 = 56887 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 38 7 (by norm_num) (by norm_num) rcnf_unsat_38_7,
    rado3_lower 38 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
