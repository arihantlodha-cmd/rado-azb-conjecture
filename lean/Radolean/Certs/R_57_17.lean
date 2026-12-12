import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_17 : (rcnf 57 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_17.lrat") (by native_decide)

/-- `R₃(57x + 17y = 17z) = 190438`. -/
theorem rado3_57_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 17 190438 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 17 (190438 - 1) c) := by
  have hN : N3 57 17 = 190438 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 17 (by norm_num) (by norm_num) rcnf_unsat_57_17,
    rado3_lower 57 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
