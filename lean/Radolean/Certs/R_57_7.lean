import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_7 : (rcnf 57 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_7.lrat") (by native_decide)

/-- `R₃(57x + 7y = 7z) = 189298`. -/
theorem rado3_57_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 7 189298 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 7 (189298 - 1) c) := by
  have hN : N3 57 7 = 189298 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 7 (by norm_num) (by norm_num) rcnf_unsat_57_7,
    rado3_lower 57 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
