import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_4 : (rcnf 51 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_4.lrat") (by native_decide)

/-- `R₃(51x + 4y = 4z) = 135712`. -/
theorem rado3_51_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 4 135712 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 4 (135712 - 1) c) := by
  have hN : N3 51 4 = 135712 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 4 (by norm_num) (by norm_num) rcnf_unsat_51_4,
    rado3_lower 51 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
