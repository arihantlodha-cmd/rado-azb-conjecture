import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_16 : (rcnf 27 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_16.lrat") (by native_decide)

/-- `R₃(27x + 16y = 16z) = 21304`. -/
theorem rado3_27_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 16 21304 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 16 (21304 - 1) c) := by
  have hN : N3 27 16 = 21304 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 16 (by norm_num) (by norm_num) rcnf_unsat_27_16,
    rado3_lower 27 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
