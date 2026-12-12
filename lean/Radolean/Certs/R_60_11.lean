import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_60_11 : (rcnf 60 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_60_11.lrat") (by native_decide)

/-- `R₃(60x + 11y = 11z) = 220981`. -/
theorem rado3_60_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 60 11 220981 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 60 11 (220981 - 1) c) := by
  have hN : N3 60 11 = 220981 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 60 11 (by norm_num) (by norm_num) rcnf_unsat_60_11,
    rado3_lower 60 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
