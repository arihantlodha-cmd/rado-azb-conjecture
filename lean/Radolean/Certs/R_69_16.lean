import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_16 : (rcnf 69 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_16.lrat") (by native_decide)

/-- `R₃(69x + 16y = 16z) = 335548`. -/
theorem rado3_69_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 16 335548 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 16 (335548 - 1) c) := by
  have hN : N3 69 16 = 335548 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 16 (by norm_num) (by norm_num) rcnf_unsat_69_16,
    rado3_lower 69 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
