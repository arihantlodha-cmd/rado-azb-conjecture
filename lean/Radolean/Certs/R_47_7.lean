import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_7 : (rcnf 47 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_7.lrat") (by native_decide)

/-- `R₃(47x + 7y = 7z) = 106738`. -/
theorem rado3_47_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 7 106738 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 7 (106738 - 1) c) := by
  have hN : N3 47 7 = 106738 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 7 (by norm_num) (by norm_num) rcnf_unsat_47_7,
    rado3_lower 47 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
