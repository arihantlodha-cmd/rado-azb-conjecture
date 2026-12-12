import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_10 : (rcnf 39 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_10.lrat") (by native_decide)

/-- `R₃(39x + 10y = 10z) = 61660`. -/
theorem rado3_39_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 10 61660 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 10 (61660 - 1) c) := by
  have hN : N3 39 10 = 61660 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 10 (by norm_num) (by norm_num) rcnf_unsat_39_10,
    rado3_lower 39 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
