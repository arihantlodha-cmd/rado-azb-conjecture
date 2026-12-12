import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_60_7 : (rcnf 60 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_60_7.lrat") (by native_decide)

/-- `R₃(60x + 7y = 7z) = 220501`. -/
theorem rado3_60_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 60 7 220501 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 60 7 (220501 - 1) c) := by
  have hN : N3 60 7 = 220501 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 60 7 (by norm_num) (by norm_num) rcnf_unsat_60_7,
    rado3_lower 60 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
