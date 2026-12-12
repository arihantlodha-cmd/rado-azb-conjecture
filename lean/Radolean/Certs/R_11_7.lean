import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_11_7 : (rcnf 11 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_11_7.lrat") (by native_decide)

/-- `R₃(11x + 7y = 7z) = 1618`. -/
theorem rado3_11_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 11 7 1618 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 11 7 (1618 - 1) c) := by
  have hN : N3 11 7 = 1618 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 11 7 (by norm_num) (by norm_num) rcnf_unsat_11_7,
    rado3_lower 11 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
