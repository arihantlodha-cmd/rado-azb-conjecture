import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_19 : (rcnf 65 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_19.lrat") (by native_decide)

/-- `R₃(65x + 19y = 19z) = 281386`. -/
theorem rado3_65_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 19 281386 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 19 (281386 - 1) c) := by
  have hN : N3 65 19 = 281386 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 19 (by norm_num) (by norm_num) rcnf_unsat_65_19,
    rado3_lower 65 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
