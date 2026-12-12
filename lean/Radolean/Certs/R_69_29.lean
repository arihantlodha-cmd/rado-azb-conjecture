import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_29 : (rcnf 69 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_29.lrat") (by native_decide)

/-- `R₃(69x + 29y = 29z) = 337342`. -/
theorem rado3_69_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 29 337342 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 29 (337342 - 1) c) := by
  have hN : N3 69 29 = 337342 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 29 (by norm_num) (by norm_num) rcnf_unsat_69_29,
    rado3_lower 69 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
