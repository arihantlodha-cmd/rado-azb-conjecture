import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_19 : (rcnf 61 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_19.lrat") (by native_decide)

/-- `R₃(61x + 19y = 19z) = 233082`. -/
theorem rado3_61_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 19 233082 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 19 (233082 - 1) c) := by
  have hN : N3 61 19 = 233082 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 19 (by norm_num) (by norm_num) rcnf_unsat_61_19,
    rado3_lower 61 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
