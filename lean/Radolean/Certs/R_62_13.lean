import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_13 : (rcnf 62 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_13.lrat") (by native_decide)

/-- `R₃(62x + 13y = 13z) = 243847`. -/
theorem rado3_62_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 13 243847 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 13 (243847 - 1) c) := by
  have hN : N3 62 13 = 243847 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 13 (by norm_num) (by norm_num) rcnf_unsat_62_13,
    rado3_lower 62 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
