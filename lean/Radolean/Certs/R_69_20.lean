import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_20 : (rcnf 69 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_20.lrat") (by native_decide)

/-- `R₃(69x + 20y = 20z) = 336100`. -/
theorem rado3_69_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 20 336100 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 20 (336100 - 1) c) := by
  have hN : N3 69 20 = 336100 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 20 (by norm_num) (by norm_num) rcnf_unsat_69_20,
    rado3_lower 69 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
