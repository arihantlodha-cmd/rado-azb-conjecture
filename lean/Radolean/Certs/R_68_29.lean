import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_29 : (rcnf 68 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_29.lrat") (by native_decide)

/-- `R₃(68x + 29y = 29z) = 323069`. -/
theorem rado3_68_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 29 323069 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 29 (323069 - 1) c) := by
  have hN : N3 68 29 = 323069 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 29 (by norm_num) (by norm_num) rcnf_unsat_68_29,
    rado3_lower 68 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
