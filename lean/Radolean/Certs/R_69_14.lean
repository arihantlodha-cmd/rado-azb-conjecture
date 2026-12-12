import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_14 : (rcnf 69 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_14.lrat") (by native_decide)

/-- `R₃(69x + 14y = 14z) = 335272`. -/
theorem rado3_69_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 14 335272 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 14 (335272 - 1) c) := by
  have hN : N3 69 14 = 335272 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 14 (by norm_num) (by norm_num) rcnf_unsat_69_14,
    rado3_lower 69 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
