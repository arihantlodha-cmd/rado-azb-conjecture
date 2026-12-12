import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_27 : (rcnf 47 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_27.lrat") (by native_decide)

/-- `R₃(47x + 27y = 27z) = 108618`. -/
theorem rado3_47_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 27 108618 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 27 (108618 - 1) c) := by
  have hN : N3 47 27 = 108618 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 27 (by norm_num) (by norm_num) rcnf_unsat_47_27,
    rado3_lower 47 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
