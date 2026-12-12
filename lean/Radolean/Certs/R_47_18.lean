import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_18 : (rcnf 47 18).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_18.lrat") (by native_decide)

/-- `R₃(47x + 18y = 18z) = 107772`. -/
theorem rado3_47_18 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 18 107772 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 18 (107772 - 1) c) := by
  have hN : N3 47 18 = 107772 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 18 (by norm_num) (by norm_num) rcnf_unsat_47_18,
    rado3_lower 47 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
