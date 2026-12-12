import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_7 : (rcnf 61 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_7.lrat") (by native_decide)

/-- `R₃(61x + 7y = 7z) = 231618`. -/
theorem rado3_61_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 7 231618 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 7 (231618 - 1) c) := by
  have hN : N3 61 7 = 231618 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 7 (by norm_num) (by norm_num) rcnf_unsat_61_7,
    rado3_lower 61 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
