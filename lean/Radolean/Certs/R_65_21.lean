import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_21 : (rcnf 65 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_21.lrat") (by native_decide)

/-- `R₃(65x + 21y = 21z) = 281646`. -/
theorem rado3_65_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 21 281646 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 21 (281646 - 1) c) := by
  have hN : N3 65 21 = 281646 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 21 (by norm_num) (by norm_num) rcnf_unsat_65_21,
    rado3_lower 65 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
