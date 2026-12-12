import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_37 : (rcnf 71 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_37.lrat") (by native_decide)

/-- `R₃(71x + 37y = 37z) = 368278`. -/
theorem rado3_71_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 37 368278 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 37 (368278 - 1) c) := by
  have hN : N3 71 37 = 368278 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 37 (by norm_num) (by norm_num) rcnf_unsat_71_37,
    rado3_lower 71 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
