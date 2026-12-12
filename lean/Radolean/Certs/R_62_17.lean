import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_17 : (rcnf 62 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_17.lrat") (by native_decide)

/-- `R₃(62x + 17y = 17z) = 244343`. -/
theorem rado3_62_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 17 244343 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 17 (244343 - 1) c) := by
  have hN : N3 62 17 = 244343 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 17 (by norm_num) (by norm_num) rcnf_unsat_62_17,
    rado3_lower 62 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
