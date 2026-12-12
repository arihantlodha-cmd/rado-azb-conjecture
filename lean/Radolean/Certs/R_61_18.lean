import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_18 : (rcnf 61 18).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_18.lrat") (by native_decide)

/-- `R₃(61x + 18y = 18z) = 232960`. -/
theorem rado3_61_18 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 18 232960 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 18 (232960 - 1) c) := by
  have hN : N3 61 18 = 232960 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 18 (by norm_num) (by norm_num) rcnf_unsat_61_18,
    rado3_lower 61 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
