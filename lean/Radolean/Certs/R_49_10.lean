import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_10 : (rcnf 49 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_10.lrat") (by native_decide)

/-- `R₃(49x + 10y = 10z) = 121080`. -/
theorem rado3_49_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 10 121080 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 10 (121080 - 1) c) := by
  have hN : N3 49 10 = 121080 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 10 (by norm_num) (by norm_num) rcnf_unsat_49_10,
    rado3_lower 49 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
