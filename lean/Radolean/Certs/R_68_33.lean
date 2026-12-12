import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_33 : (rcnf 68 33).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_33.lrat") (by native_decide)

/-- `R₃(68x + 33y = 33z) = 323613`. -/
theorem rado3_68_33 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 33 323613 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 33 (323613 - 1) c) := by
  have hN : N3 68 33 = 323613 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 33 (by norm_num) (by norm_num) rcnf_unsat_68_33,
    rado3_lower 68 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
