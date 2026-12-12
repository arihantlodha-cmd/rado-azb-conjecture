import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_13 : (rcnf 51 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_13.lrat") (by native_decide)

/-- `R₃(51x + 13y = 13z) = 136630`. -/
theorem rado3_51_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 13 136630 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 13 (136630 - 1) c) := by
  have hN : N3 51 13 = 136630 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 13 (by norm_num) (by norm_num) rcnf_unsat_51_13,
    rado3_lower 51 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
