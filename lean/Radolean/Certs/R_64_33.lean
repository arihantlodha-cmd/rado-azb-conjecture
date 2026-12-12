import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_33 : (rcnf 64 33).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_33.lrat") (by native_decide)

/-- `R₃(64x + 33y = 33z) = 270529`. -/
theorem rado3_64_33 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 33 270529 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 33 (270529 - 1) c) := by
  have hN : N3 64 33 = 270529 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 33 (by norm_num) (by norm_num) rcnf_unsat_64_33,
    rado3_lower 64 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
