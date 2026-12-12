# The three-colour Rado numbers of ax + by = bz

This repository contains a proof of Conjecture 1.1 of Ahmed, Zaman and Bright
([arXiv:2505.12085](https://arxiv.org/abs/2505.12085)):

> For coprime integers a > b >= 3 with a^2 + a + b > b^2 + ab, the 3-colour Rado number of ax + by = bz is
> a^3 + a^2 + (2b+1)a + 1.

The same formula holds for b = 2 and every odd a >= 7.

**Paper:** Arihant Lodha, *The three-colour Rado numbers of ax + by = bz*, preprint, Zenodo (2026),
[doi:10.5281/zenodo.25131076](https://doi.org/10.5281/zenodo.25131076). The source is `paper/rado3.tex`.
The preprint has not been peer reviewed.

## How the proof is split

| Part | Range | How it is checked |
|---|---|---|
| Lower bound | all admissible pairs | Lean (`lean/Radolean/Lower.lean`) |
| Upper bound, small a | 741 admissible pairs, 4 <= a <= 64 | Lean: a uniform reduction to a CNF (`Upper.lean`) plus one LRAT certificate per pair (`Certs/`) |
| Upper bound, large a | a >= 65 | Proof in the paper (Theorems 8, 10, 15, 18) |
| Window lemma (Lemma 17) | D = 3, ..., 46 | Lean: 44 LRAT certificates (`WinDef.lean`, `Window.lean`, `CertsWin/`) |
| Three-points lemma (Lemma 14) | all | Lean (`ThreePoints.lean`) |
| Theorem 18 (D <= 46), stretch lemma (Lemma 12, D <= 2a+4) | all | Lean (`SmallD.lean`, `Stretch.lean`), from the colouring conditions and Lemma 17 |

Theorems 8, 10 and 15 and the reduction for large a are proved on paper. Their finite numerical steps are short
Python checks in `paper/` (`thresh.py`, `thresh2fast.py`).

Every LRAT certificate is checked by the verified checker in Lean's standard library through `native_decide`.
Apart from that, the Lean files use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
As a sanity check, Lean rejects a window certificate when it is paired with the wrong case.
All 44 window instances were also re-solved from an independent encoding with Glucose and MiniSat (`struct/indep_sweep.log`).

## Reproducing

The certificates (up to 4.3 GB each, about 11 GB compressed in total) are not stored here. Both scripts regenerate
them deterministically with CaDiCaL and then check them in Lean:

```sh
cd lean
lake exe cache get        # Mathlib
python3 certify.py 4 64   # one certificate per admissible pair, log in certify.log
python3 certwin.py 3 46   # the 44 window certificates (D = 3..46), log in certwin.log
```

`certify.log` also records runs for a = 65 to 72, which overlap the range covered by the hand proof.

## Folders

| Folder | Contents |
|---|---|
| `paper/` | The paper source and the scripts that generate its tables and thresholds. |
| `lean/` | Lean 4 + Mathlib project. See `lean/README.md` for a file-by-file guide. |
| `struct/` | SAT experiments behind the small-D case: two-colour stretches, the window lemma, the light-colour lemma, independent re-checks. |
| `experiments/` | Earlier searches: exact values, unsatisfiable cores, the one-line reduction. |
| `NOTES.md` | Research log. |

## Citation

```bibtex
@misc{lodha2026rado,
  author    = {Lodha, Arihant},
  title     = {The three-colour {R}ado numbers of $ax + by = bz$},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25131076}
}
```
