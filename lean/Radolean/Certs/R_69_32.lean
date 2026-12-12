import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_32 : (rcnf 69 32).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_32.lrat") (by native_decide)

/-- `R₃(69x + 32y = 32z) = 337756`. -/
theorem rado3_69_32 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 32 337756 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 32 (337756 - 1) c) := by
  have hN : N3 69 32 = 337756 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 32 (by norm_num) (by norm_num) rcnf_unsat_69_32,
    rado3_lower 69 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
