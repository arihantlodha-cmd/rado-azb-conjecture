import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_50_7 : (rcnf 50 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_50_7.lrat") (by native_decide)

/-- `R₃(50x + 7y = 7z) = 128251`. -/
theorem rado3_50_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 50 7 128251 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 50 7 (128251 - 1) c) := by
  have hN : N3 50 7 = 128251 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 50 7 (by norm_num) (by norm_num) rcnf_unsat_50_7,
    rado3_lower 50 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
