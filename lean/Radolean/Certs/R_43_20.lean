import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_20 : (rcnf 43 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_20.lrat") (by native_decide)

/-- `R₃(43x + 20y = 20z) = 83120`. -/
theorem rado3_43_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 20 83120 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 20 (83120 - 1) c) := by
  have hN : N3 43 20 = 83120 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 20 (by norm_num) (by norm_num) rcnf_unsat_43_20,
    rado3_lower 43 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
