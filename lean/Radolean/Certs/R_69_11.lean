import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_11 : (rcnf 69 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_11.lrat") (by native_decide)

/-- `R₃(69x + 11y = 11z) = 334858`. -/
theorem rado3_69_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 11 334858 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 11 (334858 - 1) c) := by
  have hN : N3 69 11 = 334858 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 11 (by norm_num) (by norm_num) rcnf_unsat_69_11,
    rado3_lower 69 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
