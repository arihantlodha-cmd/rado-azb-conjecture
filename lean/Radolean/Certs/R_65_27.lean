import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_27 : (rcnf 65 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_27.lrat") (by native_decide)

/-- `R₃(65x + 27y = 27z) = 282426`. -/
theorem rado3_65_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 27 282426 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 27 (282426 - 1) c) := by
  have hN : N3 65 27 = 282426 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 27 (by norm_num) (by norm_num) rcnf_unsat_65_27,
    rado3_lower 65 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
