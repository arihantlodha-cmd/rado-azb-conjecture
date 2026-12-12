import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_7 : (rcnf 68 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_7.lrat") (by native_decide)

/-- `R₃(68x + 7y = 7z) = 320077`. -/
theorem rado3_68_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 7 320077 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 7 (320077 - 1) c) := by
  have hN : N3 68 7 = 320077 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 7 (by norm_num) (by norm_num) rcnf_unsat_68_7,
    rado3_lower 68 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
