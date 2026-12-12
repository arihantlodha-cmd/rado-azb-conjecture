import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_27 : (rcnf 70 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_27.lrat") (by native_decide)

/-- `R₃(70x + 27y = 27z) = 351751`. -/
theorem rado3_70_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 27 351751 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 27 (351751 - 1) c) := by
  have hN : N3 70 27 = 351751 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 27 (by norm_num) (by norm_num) rcnf_unsat_70_27,
    rado3_lower 70 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
