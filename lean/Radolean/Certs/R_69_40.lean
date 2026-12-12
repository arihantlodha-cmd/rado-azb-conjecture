import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_40 : (rcnf 69 40).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_40.lrat") (by native_decide)

/-- `R₃(69x + 40y = 40z) = 338860`. -/
theorem rado3_69_40 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 40 338860 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 40 (338860 - 1) c) := by
  have hN : N3 69 40 = 338860 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 40 (by norm_num) (by norm_num) rcnf_unsat_69_40,
    rado3_lower 69 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
