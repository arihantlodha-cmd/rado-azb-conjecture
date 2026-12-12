import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_18 : (rcnf 71 18).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_18.lrat") (by native_decide)

/-- `R₃(71x + 18y = 18z) = 365580`. -/
theorem rado3_71_18 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 18 365580 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 18 (365580 - 1) c) := by
  have hN : N3 71 18 = 365580 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 18 (by norm_num) (by norm_num) rcnf_unsat_71_18,
    rado3_lower 71 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
