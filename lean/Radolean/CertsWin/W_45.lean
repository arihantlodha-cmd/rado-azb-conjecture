import Radolean.Window

open Std.Sat

namespace Rado.Win

theorem wcnf_unsat_45 : (wcnf 45 139 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs_win/w_45.lrat") (by native_decide)

/-- Window light lemma for `D = 45` on `[0, 139]`: one of the colours `0, 1` occurs at most twice among
`f 2, …, f (139 - 2)`. -/
theorem window_45 (F P : ℕ → ℕ) (hF : ∀ j, F j < 3) (hP : ∀ u, P u < 3)
    (hg : ∀ i j, i < j → j ≤ 139 → ¬ (F i = F j ∧ F j = P (j - i)))
    (hlt : ∀ u, 1 ≤ u → u < 45 → P u ≠ 2) (hD2 : P 45 = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < 45 ∧ P u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < 45 ∧ P u = 1) :
    cnt F 2 0 (nI 139 2) ≤ 2 ∨ cnt F 2 1 (nI 139 2) ≤ 2 :=
  window_of_unsat 45 139 2 wcnf_unsat_45 F P hF hP hg (by norm_num) hlt hD2 h0 h1 (by norm_num)

end Rado.Win
