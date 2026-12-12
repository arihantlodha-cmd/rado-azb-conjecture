import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_11 : (rcnf 47 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_11.lrat") (by native_decide)

/-- `R₃(47x + 11y = 11z) = 107114`. -/
theorem rado3_47_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 11 107114 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 11 (107114 - 1) c) := by
  have hN : N3 47 11 = 107114 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 11 (by norm_num) (by norm_num) rcnf_unsat_47_11,
    rado3_lower 47 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
