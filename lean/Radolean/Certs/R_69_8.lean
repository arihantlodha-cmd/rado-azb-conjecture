import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_8 : (rcnf 69 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_8.lrat") (by native_decide)

/-- `R₃(69x + 8y = 8z) = 334444`. -/
theorem rado3_69_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 8 334444 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 8 (334444 - 1) c) := by
  have hN : N3 69 8 = 334444 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 8 (by norm_num) (by norm_num) rcnf_unsat_69_8,
    rado3_lower 69 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
