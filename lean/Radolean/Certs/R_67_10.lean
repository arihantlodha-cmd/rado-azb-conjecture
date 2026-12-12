import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_10 : (rcnf 67 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_10.lrat") (by native_decide)

/-- `R₃(67x + 10y = 10z) = 306660`. -/
theorem rado3_67_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 10 306660 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 10 (306660 - 1) c) := by
  have hN : N3 67 10 = 306660 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 10 (by norm_num) (by norm_num) rcnf_unsat_67_10,
    rado3_lower 67 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
