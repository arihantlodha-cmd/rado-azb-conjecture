import Radolean.Window

open Std.Sat

namespace Rado.Win

theorem wcnf_unsat_12 : (wcnf 12 44 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs_win/w_12.lrat") (by native_decide)

/-- Window light lemma for `D = 12` on `[0, 44]`: one of the colours `0, 1` occurs at most twice among
`f 2, …, f (44 - 2)`. -/
theorem window_12 (F P : ℕ → ℕ) (hF : ∀ j, F j < 3) (hP : ∀ u, P u < 3)
    (hg : ∀ i j, i < j → j ≤ 44 → ¬ (F i = F j ∧ F j = P (j - i)))
    (hlt : ∀ u, 1 ≤ u → u < 12 → P u ≠ 2) (hD2 : P 12 = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < 12 ∧ P u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < 12 ∧ P u = 1) :
    cnt F 2 0 (nI 44 2) ≤ 2 ∨ cnt F 2 1 (nI 44 2) ≤ 2 :=
  window_of_unsat 12 44 2 wcnf_unsat_12 F P hF hP hg (by norm_num) hlt hD2 h0 h1 (by norm_num)

end Rado.Win
