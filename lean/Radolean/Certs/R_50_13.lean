import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_50_13 : (rcnf 50 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_50_13.lrat") (by native_decide)

/-- `R₃(50x + 13y = 13z) = 128851`. -/
theorem rado3_50_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 50 13 128851 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 50 13 (128851 - 1) c) := by
  have hN : N3 50 13 = 128851 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 50 13 (by norm_num) (by norm_num) rcnf_unsat_50_13,
    rado3_lower 50 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
