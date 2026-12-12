import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_13 : (rcnf 57 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_13.lrat") (by native_decide)

/-- `R₃(57x + 13y = 13z) = 189982`. -/
theorem rado3_57_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 13 189982 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 13 (189982 - 1) c) := by
  have hN : N3 57 13 = 189982 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 13 (by norm_num) (by norm_num) rcnf_unsat_57_13,
    rado3_lower 57 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
