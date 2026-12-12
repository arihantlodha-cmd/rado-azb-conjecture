import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_26 : (rcnf 51 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_26.lrat") (by native_decide)

/-- `R₃(51x + 26y = 26z) = 137956`. -/
theorem rado3_51_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 26 137956 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 26 (137956 - 1) c) := by
  have hN : N3 51 26 = 137956 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 26 (by norm_num) (by norm_num) rcnf_unsat_51_26,
    rado3_lower 51 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
