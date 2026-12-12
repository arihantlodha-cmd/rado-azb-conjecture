import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_5 : (rcnf 64 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_5.lrat") (by native_decide)

/-- `R₃(64x + 5y = 5z) = 266945`. -/
theorem rado3_64_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 5 266945 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 5 (266945 - 1) c) := by
  have hN : N3 64 5 = 266945 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 5 (by norm_num) (by norm_num) rcnf_unsat_64_5,
    rado3_lower 64 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
