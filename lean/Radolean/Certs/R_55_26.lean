import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_26 : (rcnf 55 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_26.lrat") (by native_decide)

/-- `R₃(55x + 26y = 26z) = 172316`. -/
theorem rado3_55_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 26 172316 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 26 (172316 - 1) c) := by
  have hN : N3 55 26 = 172316 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 26 (by norm_num) (by norm_num) rcnf_unsat_55_26,
    rado3_lower 55 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
