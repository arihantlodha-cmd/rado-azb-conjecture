import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_16 : (rcnf 47 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_16.lrat") (by native_decide)

/-- `R₃(47x + 16y = 16z) = 107584`. -/
theorem rado3_47_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 16 107584 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 16 (107584 - 1) c) := by
  have hN : N3 47 16 = 107584 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 16 (by norm_num) (by norm_num) rcnf_unsat_47_16,
    rado3_lower 47 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
