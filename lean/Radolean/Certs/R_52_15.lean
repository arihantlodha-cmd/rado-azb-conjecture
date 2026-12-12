import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_15 : (rcnf 52 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_15.lrat") (by native_decide)

/-- `R₃(52x + 15y = 15z) = 144925`. -/
theorem rado3_52_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 15 144925 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 15 (144925 - 1) c) := by
  have hN : N3 52 15 = 144925 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 15 (by norm_num) (by norm_num) rcnf_unsat_52_15,
    rado3_lower 52 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
