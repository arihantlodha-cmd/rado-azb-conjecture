import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_22 : (rcnf 39 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_22.lrat") (by native_decide)

/-- `R₃(39x + 22y = 22z) = 62596`. -/
theorem rado3_39_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 22 62596 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 22 (62596 - 1) c) := by
  have hN : N3 39 22 = 62596 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 22 (by norm_num) (by norm_num) rcnf_unsat_39_22,
    rado3_lower 39 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
