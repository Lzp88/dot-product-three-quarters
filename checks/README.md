# Numerical checks

These scripts test the statements of the paper on examples. They are
consistency tests, not a proof, and nothing here is a formal verification.
Lemma and theorem numbers refer to `paper/dot_products_three_quarters.pdf`.

| Script | Paper | What is tested | Arithmetic |
| --- | --- | --- | --- |
| `check_reduction.py` | Section 2 | Lemma 2.2 (weak Freiman), Lemma 2.3 (dot products pay for rank), the conditional exponent `(2β−1)/(3β−2)` | exact (integer exponent vectors) |
| `check_forests.py` | Section 3 | Lemma 3.1 (maximal inequality, sharp envelope by linear programming), Lemma 3.3 (spreading), Lemma 3.5 (signed forests), Lemma 3.6 (projection, random priorities) | exact rationals; floating point for the linear programs |
| `check_finite_places.py` | Sections 4 and 5 | For rational unit vectors and for directions of rational slope (Remark 4.4): Lemma 5.1, Lemma 5.2 and Theorem 4.1 at every prime; then the product formula, the gap, the dimension count, the summed budgets from the proof of Proposition 3.4, and `n ≤ 420 ρ²` | exact at each prime; floating point for the sums with weights `log p` |
| `check_examples.py` | Introduction, Remark 4.5 | The rank of the grid directions (footnote in the introduction), the cyclotomic units, and the three directions of rank one with unbounded field degree | exact, and 60-digit arithmetic for the roots |
| `check_grid.py` | Section 6 | The function `F` and Lemma 6.1 (numerical integration); the identities of Sections 4.1 and 6; Lemmas 6.2, 6.4, 6.5, 6.6 and the two estimates of Theorem 4.2 on simulated random grids | floating point, Monte Carlo |

## What the checks do not cover

* The Szemerédi–Trotter theorem and Freiman's lemma are used as published
  results.
* Proposition 3.4 is tested only through its summed budgets on rational
  unit vectors and on rational slopes, where every place is finite.
* The quantity `Z(W)` is a maximum over a nonconvex set. Wherever an
  inequality has `Z(W)` on its larger side, the scripts replace it by the
  value at the explicit witness constructed in the proof, which is smaller.
* The infinite places are tested on the local statements of Section 6 only;
  there is no end-to-end test over a number field other than `ℚ`.
* Lemma 4.3 (finite exact specialization) is not tested.
* Statements about expectations over the random grid are tested up to
  sampling noise, with the tolerance printed by the script.

## Running

```
pip install numpy scipy sympy
python checks/check_reduction.py
python checks/check_forests.py
python checks/check_finite_places.py
python checks/check_examples.py
python checks/check_grid.py
```

Each script prints `PASS`/`FAIL` lines, ends with `ALL CHECKS PASSED`, and
exits with status 0 when every test passes. Random seeds are fixed. The
outputs of a run with Python 3.11.9, numpy 2.4.6, scipy 1.17.1 and
sympy 1.14.0 (with mpmath 1.3.0) are in `results/`. The five scripts take
about a minute and a half together.
