import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_26 : (rcnf 71 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_26.lrat") (by native_decide)

/-- `R₃(71x + 26y = 26z) = 366716`. -/
theorem rado3_71_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 26 366716 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 26 (366716 - 1) c) := by
  have hN : N3 71 26 = 366716 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 26 (by norm_num) (by norm_num) rcnf_unsat_71_26,
    rado3_lower 71 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
