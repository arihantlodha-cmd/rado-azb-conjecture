import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_26 : (rcnf 47 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_26.lrat") (by native_decide)

/-- `R₃(47x + 26y = 26z) = 108524`. -/
theorem rado3_47_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 26 108524 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 26 (108524 - 1) c) := by
  have hN : N3 47 26 = 108524 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 26 (by norm_num) (by norm_num) rcnf_unsat_47_26,
    rado3_lower 47 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
