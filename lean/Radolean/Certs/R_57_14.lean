import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_14 : (rcnf 57 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_14.lrat") (by native_decide)

/-- `R₃(57x + 14y = 14z) = 190096`. -/
theorem rado3_57_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 14 190096 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 14 (190096 - 1) c) := by
  have hN : N3 57 14 = 190096 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 14 (by norm_num) (by norm_num) rcnf_unsat_57_14,
    rado3_lower 57 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
