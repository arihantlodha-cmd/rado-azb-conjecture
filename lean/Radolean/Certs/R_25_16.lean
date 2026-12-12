import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_25_16 : (rcnf 25 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_25_16.lrat") (by native_decide)

/-- `R₃(25x + 16y = 16z) = 17076`. -/
theorem rado3_25_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 25 16 17076 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 25 16 (17076 - 1) c) := by
  have hN : N3 25 16 = 17076 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 25 16 (by norm_num) (by norm_num) rcnf_unsat_25_16,
    rado3_lower 25 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
