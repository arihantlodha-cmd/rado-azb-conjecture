import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_33 : (rcnf 67 33).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_33.lrat") (by native_decide)

/-- `R₃(67x + 33y = 33z) = 309742`. -/
theorem rado3_67_33 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 33 309742 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 33 (309742 - 1) c) := by
  have hN : N3 67 33 = 309742 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 33 (by norm_num) (by norm_num) rcnf_unsat_67_33,
    rado3_lower 67 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
