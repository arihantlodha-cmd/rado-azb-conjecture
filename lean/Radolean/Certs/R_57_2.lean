import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_2 : (rcnf 57 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_2.lrat") (by native_decide)

/-- `R₃(57x + 2y = 2z) = 188728`. -/
theorem rado3_57_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 2 188728 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 2 (188728 - 1) c) := by
  have hN : N3 57 2 = 188728 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 2 (by norm_num) (by norm_num) rcnf_unsat_57_2,
    rado3_lower 57 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
