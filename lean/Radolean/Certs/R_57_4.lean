import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_4 : (rcnf 57 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_4.lrat") (by native_decide)

/-- `R₃(57x + 4y = 4z) = 188956`. -/
theorem rado3_57_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 4 188956 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 4 (188956 - 1) c) := by
  have hN : N3 57 4 = 188956 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 4 (by norm_num) (by norm_num) rcnf_unsat_57_4,
    rado3_lower 57 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
