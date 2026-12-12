import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_50_27 : (rcnf 50 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_50_27.lrat") (by native_decide)

/-- `R₃(50x + 27y = 27z) = 130251`. -/
theorem rado3_50_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 50 27 130251 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 50 27 (130251 - 1) c) := by
  have hN : N3 50 27 = 130251 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 50 27 (by norm_num) (by norm_num) rcnf_unsat_50_27,
    rado3_lower 50 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
