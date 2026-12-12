import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_35 : (rcnf 69 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_35.lrat") (by native_decide)

/-- `R₃(69x + 35y = 35z) = 338170`. -/
theorem rado3_69_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 35 338170 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 35 (338170 - 1) c) := by
  have hN : N3 69 35 = 338170 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 35 (by norm_num) (by norm_num) rcnf_unsat_69_35,
    rado3_lower 69 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
