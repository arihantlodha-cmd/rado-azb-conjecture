import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_30_13 : (rcnf 30 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_30_13.lrat") (by native_decide)

/-- `R₃(30x + 13y = 13z) = 28711`. -/
theorem rado3_30_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 30 13 28711 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 30 13 (28711 - 1) c) := by
  have hN : N3 30 13 = 28711 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 30 13 (by norm_num) (by norm_num) rcnf_unsat_30_13,
    rado3_lower 30 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
