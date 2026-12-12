import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_44_27 : (rcnf 44 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_44_27.lrat") (by native_decide)

/-- `R₃(44x + 27y = 27z) = 89541`. -/
theorem rado3_44_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 44 27 89541 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 44 27 (89541 - 1) c) := by
  have hN : N3 44 27 = 89541 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 44 27 (by norm_num) (by norm_num) rcnf_unsat_44_27,
    rado3_lower 44 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
