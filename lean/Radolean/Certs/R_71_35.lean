import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_35 : (rcnf 71 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_35.lrat") (by native_decide)

/-- `R₃(71x + 35y = 35z) = 367994`. -/
theorem rado3_71_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 35 367994 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 35 (367994 - 1) c) := by
  have hN : N3 71 35 = 367994 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 35 (by norm_num) (by norm_num) rcnf_unsat_71_35,
    rado3_lower 71 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
