import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_35 : (rcnf 68 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_35.lrat") (by native_decide)

/-- `R₃(68x + 35y = 35z) = 323885`. -/
theorem rado3_68_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 35 323885 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 35 (323885 - 1) c) := by
  have hN : N3 68 35 = 323885 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 35 (by norm_num) (by norm_num) rcnf_unsat_68_35,
    rado3_lower 68 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
