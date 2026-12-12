import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_24 : (rcnf 71 24).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_24.lrat") (by native_decide)

/-- `R₃(71x + 24y = 24z) = 366432`. -/
theorem rado3_71_24 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 24 366432 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 24 (366432 - 1) c) := by
  have hN : N3 71 24 = 366432 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 24 (by norm_num) (by norm_num) rcnf_unsat_71_24,
    rado3_lower 71 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
