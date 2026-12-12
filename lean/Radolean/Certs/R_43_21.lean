import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_21 : (rcnf 43 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_21.lrat") (by native_decide)

/-- `R₃(43x + 21y = 21z) = 83206`. -/
theorem rado3_43_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 21 83206 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 21 (83206 - 1) c) := by
  have hN : N3 43 21 = 83206 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 21 (by norm_num) (by norm_num) rcnf_unsat_43_21,
    rado3_lower 43 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
