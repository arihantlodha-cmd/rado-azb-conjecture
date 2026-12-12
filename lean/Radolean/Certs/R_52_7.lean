import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_7 : (rcnf 52 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_7.lrat") (by native_decide)

/-- `R₃(52x + 7y = 7z) = 144093`. -/
theorem rado3_52_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 7 144093 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 7 (144093 - 1) c) := by
  have hN : N3 52 7 = 144093 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 7 (by norm_num) (by norm_num) rcnf_unsat_52_7,
    rado3_lower 52 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
