import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_29 : (rcnf 49 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_29.lrat") (by native_decide)

/-- `R₃(49x + 29y = 29z) = 122942`. -/
theorem rado3_49_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 29 122942 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 29 (122942 - 1) c) := by
  have hN : N3 49 29 = 122942 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 29 (by norm_num) (by norm_num) rcnf_unsat_49_29,
    rado3_lower 49 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
