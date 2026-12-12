import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_33 : (rcnf 71 33).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_33.lrat") (by native_decide)

/-- `R₃(71x + 33y = 33z) = 367710`. -/
theorem rado3_71_33 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 33 367710 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 33 (367710 - 1) c) := by
  have hN : N3 71 33 = 367710 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 33 (by norm_num) (by norm_num) rcnf_unsat_71_33,
    rado3_lower 71 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
