import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_7 : (rcnf 27 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_7.lrat") (by native_decide)

/-- `R₃(27x + 7y = 7z) = 20818`. -/
theorem rado3_27_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 7 20818 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 7 (20818 - 1) c) := by
  have hN : N3 27 7 = 20818 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 7 (by norm_num) (by norm_num) rcnf_unsat_27_7,
    rado3_lower 27 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
