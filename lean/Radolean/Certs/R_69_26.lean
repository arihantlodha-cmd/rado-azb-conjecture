import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_26 : (rcnf 69 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_26.lrat") (by native_decide)

/-- `R₃(69x + 26y = 26z) = 336928`. -/
theorem rado3_69_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 26 336928 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 26 (336928 - 1) c) := by
  have hN : N3 69 26 = 336928 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 26 (by norm_num) (by norm_num) rcnf_unsat_69_26,
    rado3_lower 69 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
