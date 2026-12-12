import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_23_10 : (rcnf 23 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_23_10.lrat") (by native_decide)

/-- `R₃(23x + 10y = 10z) = 13180`. -/
theorem rado3_23_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 23 10 13180 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 23 10 (13180 - 1) c) := by
  have hN : N3 23 10 = 13180 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 23 10 (by norm_num) (by norm_num) rcnf_unsat_23_10,
    rado3_lower 23 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
