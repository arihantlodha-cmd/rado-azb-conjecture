import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_17_7 : (rcnf 17 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_17_7.lrat") (by native_decide)

/-- `R₃(17x + 7y = 7z) = 5458`. -/
theorem rado3_17_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 17 7 5458 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 17 7 (5458 - 1) c) := by
  have hN : N3 17 7 = 5458 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 17 7 (by norm_num) (by norm_num) rcnf_unsat_17_7,
    rado3_lower 17 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
