import Radolean.Window

open Std.Sat

namespace Rado.Win

theorem wcnf_unsat_3 : (wcnf 3 44 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs_win/w_3.lrat") (by native_decide)

/-- Window light lemma for `D = 3` on `[0, 44]`: one of the colours `0, 1` occurs at most twice among
`f 4, …, f (44 - 4)`. -/
theorem window_3 (F P : ℕ → ℕ) (hF : ∀ j, F j < 3) (hP : ∀ u, P u < 3)
    (hg : ∀ i j, i < j → j ≤ 44 → ¬ (F i = F j ∧ F j = P (j - i)))
    (hlt : ∀ u, 1 ≤ u → u < 3 → P u ≠ 2) (hD2 : P 3 = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < 3 ∧ P u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < 3 ∧ P u = 1) :
    cnt F 4 0 (nI 44 4) ≤ 2 ∨ cnt F 4 1 (nI 44 4) ≤ 2 :=
  window_of_unsat 3 44 4 wcnf_unsat_3 F P hF hP hg (by norm_num) hlt hD2 h0 h1 (by norm_num)

end Rado.Win
