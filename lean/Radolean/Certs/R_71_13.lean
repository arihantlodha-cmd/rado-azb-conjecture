import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_13 : (rcnf 71 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_13.lrat") (by native_decide)

/-- `R₃(71x + 13y = 13z) = 364870`. -/
theorem rado3_71_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 13 364870 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 13 (364870 - 1) c) := by
  have hN : N3 71 13 = 364870 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 13 (by norm_num) (by norm_num) rcnf_unsat_71_13,
    rado3_lower 71 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
