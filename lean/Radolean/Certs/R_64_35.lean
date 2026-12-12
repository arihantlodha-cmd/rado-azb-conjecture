import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_35 : (rcnf 64 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_35.lrat") (by native_decide)

/-- `R₃(64x + 35y = 35z) = 270785`. -/
theorem rado3_64_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 35 270785 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 35 (270785 - 1) c) := by
  have hN : N3 64 35 = 270785 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 35 (by norm_num) (by norm_num) rcnf_unsat_64_35,
    rado3_lower 64 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
