# Three-colour Rado numbers for ax + by = bz

Work on Conjecture 1.1 of Ahmed, Zaman and Bright (arXiv:2505.12085): for coprime 2 <= b < a with b^2 + ab < a^2 + a + b,
the 3-colour Rado number of ax + by = bz is a^3 + a^2 + (2b+1)a + 1.

**Results so far**

* The lower bound for every admissible pair, proved in Lean (`lean/Radolean/Lower.lean`, standard axioms only).
* The exact value for all 646 admissible pairs with a <= 60, proved in Lean: a uniform reduction of the upper bound to a CNF
  (`lean/Radolean/Upper.lean`) plus one checked LRAT certificate per pair (`lean/Radolean/Certs/`). Extension to a = 61..68 in progress.
* A partial proof for all a: the conjecture reduces to a statement about one line of the colouring. That statement holds
  unless a parameter D is small (D < 4.5a for a >= 36).
* For a >= 29 the remaining case reduces to a statement about 3-colourings that involves only D (the "window law").
  It is checked by SAT for D <= 18. A weak form of a related light-colour statement would settle the conjecture completely.

| Folder | Contents |
|---|---|
| `paper/` | Paper draft `rado3.tex` / `rado3.pdf`, with the scripts that generate its tables and thresholds. |
| `lean/` | Lean 4 + Mathlib project. `certify.py a_min a_max` generates the CNF with `lake exe gencnf`, runs CaDiCaL with LRAT output, then checks the certificate in Lean. Log: `certify.log`. |
| `struct/` | SAT experiments for the small-D case: two-colour stretches, rigidity, window law, light-colour lemma. |
| `experiments/` | Earlier searches: exact values, cores, the one-line reduction, local lemma checks. |
| `NOTES.md` | Research log. |

The LRAT certificates (several GB) are not stored here. `certify.py` regenerates them deterministically.
