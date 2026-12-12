import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_37 : (rcnf 62 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_37.lrat") (by native_decide)

/-- `R₃(62x + 37y = 37z) = 246823`. -/
theorem rado3_62_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 37 246823 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 37 (246823 - 1) c) := by
  have hN : N3 62 37 = 246823 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 37 (by norm_num) (by norm_num) rcnf_unsat_62_37,
    rado3_lower 62 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
