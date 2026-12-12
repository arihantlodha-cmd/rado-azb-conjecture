import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_44_5 : (rcnf 44 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_44_5.lrat") (by native_decide)

/-- `R₃(44x + 5y = 5z) = 87605`. -/
theorem rado3_44_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 44 5 87605 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 44 5 (87605 - 1) c) := by
  have hN : N3 44 5 = 87605 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 44 5 (by norm_num) (by norm_num) rcnf_unsat_44_5,
    rado3_lower 44 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
