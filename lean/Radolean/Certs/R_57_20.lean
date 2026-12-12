import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_20 : (rcnf 57 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_20.lrat") (by native_decide)

/-- `R₃(57x + 20y = 20z) = 190780`. -/
theorem rado3_57_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 20 190780 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 20 (190780 - 1) c) := by
  have hN : N3 57 20 = 190780 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 20 (by norm_num) (by norm_num) rcnf_unsat_57_20,
    rado3_lower 57 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
