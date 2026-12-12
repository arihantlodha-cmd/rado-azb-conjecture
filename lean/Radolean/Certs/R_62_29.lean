import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_29 : (rcnf 62 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_29.lrat") (by native_decide)

/-- `R₃(62x + 29y = 29z) = 245831`. -/
theorem rado3_62_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 29 245831 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 29 (245831 - 1) c) := by
  have hN : N3 62 29 = 245831 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 29 (by norm_num) (by norm_num) rcnf_unsat_62_29,
    rado3_lower 62 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
