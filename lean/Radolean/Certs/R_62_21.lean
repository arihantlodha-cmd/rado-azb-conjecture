import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_21 : (rcnf 62 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_21.lrat") (by native_decide)

/-- `R₃(62x + 21y = 21z) = 244839`. -/
theorem rado3_62_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 21 244839 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 21 (244839 - 1) c) := by
  have hN : N3 62 21 = 244839 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 21 (by norm_num) (by norm_num) rcnf_unsat_62_21,
    rado3_lower 62 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
