import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_7 : (rcnf 39 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_7.lrat") (by native_decide)

/-- `R₃(39x + 7y = 7z) = 61426`. -/
theorem rado3_39_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 7 61426 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 7 (61426 - 1) c) := by
  have hN : N3 39 7 = 61426 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 7 (by norm_num) (by norm_num) rcnf_unsat_39_7,
    rado3_lower 39 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
