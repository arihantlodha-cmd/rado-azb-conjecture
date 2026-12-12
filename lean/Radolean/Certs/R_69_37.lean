import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_37 : (rcnf 69 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_37.lrat") (by native_decide)

/-- `R₃(69x + 37y = 37z) = 338446`. -/
theorem rado3_69_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 37 338446 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 37 (338446 - 1) c) := by
  have hN : N3 69 37 = 338446 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 37 (by norm_num) (by norm_num) rcnf_unsat_69_37,
    rado3_lower 69 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
