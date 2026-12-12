import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_7 : (rcnf 33 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_7.lrat") (by native_decide)

/-- `R₃(33x + 7y = 7z) = 37522`. -/
theorem rado3_33_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 7 37522 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 7 (37522 - 1) c) := by
  have hN : N3 33 7 = 37522 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 7 (by norm_num) (by norm_num) rcnf_unsat_33_7,
    rado3_lower 33 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
