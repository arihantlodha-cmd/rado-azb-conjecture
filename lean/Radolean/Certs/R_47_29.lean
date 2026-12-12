import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_29 : (rcnf 47 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_29.lrat") (by native_decide)

/-- `R₃(47x + 29y = 29z) = 108806`. -/
theorem rado3_47_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 29 108806 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 29 (108806 - 1) c) := by
  have hN : N3 47 29 = 108806 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 29 (by norm_num) (by norm_num) rcnf_unsat_47_29,
    rado3_lower 47 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
