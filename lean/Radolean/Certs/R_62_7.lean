import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_7 : (rcnf 62 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_7.lrat") (by native_decide)

/-- `R₃(62x + 7y = 7z) = 243103`. -/
theorem rado3_62_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 7 243103 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 7 (243103 - 1) c) := by
  have hN : N3 62 7 = 243103 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 7 (by norm_num) (by norm_num) rcnf_unsat_62_7,
    rado3_lower 62 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
