import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_37 : (rcnf 70 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_37.lrat") (by native_decide)

/-- `R₃(70x + 37y = 37z) = 353151`. -/
theorem rado3_70_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 37 353151 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 37 (353151 - 1) c) := by
  have hN : N3 70 37 = 353151 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 37 (by norm_num) (by norm_num) rcnf_unsat_70_37,
    rado3_lower 70 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
