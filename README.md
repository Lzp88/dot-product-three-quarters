# Distinct dot products and the multiplicative rank of directions

[![ci](https://github.com/Lzp88/dot-product-three-quarters/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/Lzp88/dot-product-three-quarters/actions/workflows/ci.yml)
[![Paperlane Lean: builds](https://pragyaangaur.dev/paperlane/lean/Lzp88/dot-product-three-quarters.svg)](https://pragyaangaur.dev/paperlane/lean/Lzp88/dot-product-three-quarters.html)

Companion repository for the paper

> Zhipeng Lu, *Distinct dot products and the multiplicative rank of
> directions* (2026), [arXiv:2612.19107](https://arxiv.org/abs/2612.19107).
> [`paper/dot_products_three_quarters.pdf`](paper/dot_products_three_quarters.pdf)

**Main result.** For every finite `P ⊂ ℝ²`,

```
|{p·q : p, q ∈ P}| ≫ |P|^(3/4),
```

with an absolute constant. The previous exponents were
`199/295 = 2/3 + 7/885` ([arXiv:2609.06730](https://arxiv.org/abs/2609.06730)),
`2/3 + 7/1425` (Kokkinos, Discrete Math. 2027), and `2/3 + 1/3057`
(Hanson–Roche-Newton–Senger, J. Lond. Math. Soc. 2023).

**Rational directions and integer points.** Let `P ⊂ ℝ²` be a finite set
of `N ≥ 2` points, each a nonnegative multiple of an integer vector whose
coordinates are at most `X` in absolute value; for instance `P ⊂ ℤ²` with
coordinates at most `X`. Then

```
|{p·q : p, q ∈ P}| ≫ N / log(2X).
```

The points on each ray are arbitrary; only the directions are arithmetic.
The bound is nearly linear when `X` is polynomial in `N`, and sharp up to
the logarithm for the grid.

**Equally spaced directions.** For `D ≥ 2` and `0 < Dα ≤ π/6`, the
multiplicative rank `ρ` of the cosines `cos(kα)`, `1 ≤ k < D`, of the
differences of the angles `0, α, …, (D−1)α` satisfies

```
ρ ≫ D / log⁶(2D).
```

Consequently a set with `h` points other than the origin on each of `D`
equally spaced rays has at least `h + c·hD / log⁶(2D)` distinct dot
products.

**Beyond 3/4.** The exponent `3/4` is not a barrier. The separate note
[`paper/beyond_three_quarters.pdf`](paper/beyond_three_quarters.pdf) proves

```
|{p·q : p, q ∈ P}| ≥ c |P|^(3/4 + e)
```

with absolute constants `c > 0` and `e > 0`. The gain `e` is extremely
small (the reciprocal of a tower of exponentials) and no attempt was made to
optimize it. The proof uses the results of the paper, an energy estimate for
the full set of dot products, the Balog–Szemerédi–Gowers and weak polynomial
Freiman–Ruzsa theorems, and a count of the solutions of
`x² + y² + z² − 2xyz = 1` in cosets of a group of small rank by the theorem
of Evertse, Schlickewei and Schmidt on unit equations. The note is not
formalized.

## How the proof goes

Let `P` have `N` points on `D` rays through the origin, inside a sector of
angle `π/6`, and let `t` be the number of dot products.

* The Szemerédi–Trotter theorem gives `t ≫ √(ND)`. This is strong when
  there are many directions.
* The new inequality goes in the opposite direction: `N ≪ t√D`. Few dot
  products force many directions. Together the two bounds give
  `N³ ≪ t⁴`.
* The new inequality rests on the **angular rank theorem**: if
  `u_1, …, u_D` are distinct unit vectors whose angles lie in an interval
  of width `π/6`, and `ρ` is the rank of the multiplicative group generated
  by the cosines `u_i·u_j`, then `D ≪ ρ²`.
* The angular rank theorem is proved place by place in a number field: the
  product formula, a positive semidefinite correction at every place, and
  two budgets paid for by the rank. The finite places adapt the mechanism
  of the Lean proof of Erdős problem 126
  ([tadamcz/erdos126](https://github.com/tadamcz/erdos126)). The infinite
  places are new: the cells of a random dyadic grid in the plane replace
  the residue classes.
* For directions of rational slope the finite places suffice, with the
  explicit bound `D ≤ 420 ρ²`; so for point sets `P ⊂ ℚ²` the proof of the
  main result uses only the finite places.
* A bound `D ≪ ρ^β` with `1 < β ≤ 2` would give the exponent
  `(2β − 1)/(3β − 2)`. We do not know whether any `β < 2` holds.
* For the directions of integer vectors the rank enters linearly: if
  `v_1, …, v_n ∈ ℤ²` have distinct directions in an arc of width `π/6`, then
  `(log 3 / 2) · n(n−1) ≤ 5ρ · Σ log |v_i|²`. The second budget is replaced
  by the heights of the vectors: at a prime the negative part of the local
  matrix is bounded by the valuations of the norms, and a matching uses
  every vector once. With a weighted form of the reduction above (the
  cosets are fixed once for all prefixes of the rays, which avoids a second
  logarithm) this gives the bound for rational directions, without the
  Szemerédi–Trotter theorem. For real
  directions the heights are not under control, and this is what separates
  `3/4` from a nearly linear bound.
* For equally spaced directions write `z = e^{2iα}`, so that
  `cos²(kα) = (1 + z^k)² / (4 z^k)`. If `cos α` is transcendental the
  cosines are multiplicatively independent. Otherwise `z` is algebraic. If
  its height is large, the product formula gives for most primes `p` a
  place at which `Φ_{2p}(z)` is small and the other `Φ_{2q}(z)` are not. If
  its height is small, Dobrowolski's theorem makes the degree of `z` large,
  many conjugates are close to the unit circle and well separated, and a
  large sieve inequality shows that the matrix `log|1 + z_σ^p|` has large
  rank.

## Status

This is a preprint. It has not been peer reviewed. The proofs of the five
theorems of the introduction are formalized in Lean 4 in [`lean/`](lean/):
the angular rank theorem and the rank–height theorem with no hypothesis,
the main theorem with the Szemerédi–Trotter theorem and Freiman's lemma as
hypotheses, the theorem for rational directions with Freiman's lemma as a
hypothesis, and the theorem for equally spaced directions with
Dobrowolski's theorem (and Freiman's lemma, for its statement on dot
products) as hypotheses, since mathlib contains none of the three. For point sets with rational
coordinates the formal proof of the main theorem uses only the finite
places. The remarks other than Remark 4.4 and the examples of the
introduction are not formalized. The scripts in
[`checks/`](checks/) test the statements of the paper on examples; they
are consistency tests, not a proof. Comments and corrections are welcome: please open an issue.

## Repository layout

```
paper/    LaTeX source and compiled PDF of the paper, and of the separate
          note beyond_three_quarters on the exponent 3/4 + e
checks/   Python scripts testing statements of the paper on examples
  check_reduction.py       Section 2: coset counting, exact
  check_forests.py         Section 3: maximal inequality, signed forests, exact
  check_finite_places.py   Sections 4-5: every prime, for rational unit vectors
                           and for rational slopes, and the assembly over all
                           primes, exact
  check_examples.py        the examples of the introduction and of Remark 4.5
  check_grid.py            Section 6: the random dyadic grid, by simulation
  results/                 captured outputs of the five scripts
  README.md                what each script tests and what it does not
lean/     Lean 4 / mathlib formalization of the proofs of Theorems 1.1 to
          1.5 (see lean/README.md)
```

## Reproducing

```
pip install numpy scipy sympy
python checks/check_reduction.py
python checks/check_forests.py
python checks/check_finite_places.py
python checks/check_examples.py
python checks/check_grid.py

cd paper && pdflatex dot_products_three_quarters.tex   # run twice

cd lean && lake exe cache get && lake build             # Lean 4.33.0
```

Each script prints `PASS` lines and exits 0.

## Use of AI

The initial ideas and the research direction are due to the author. The
finite-place construction and the two-budget strategy adapt the mechanism
of the Lean proof of Erdős problem 126, found by a language model in the
FrontierMath Erdős project
([arXiv:2609.25050](https://arxiv.org/abs/2609.25050)). The majority of the
technical work was carried out by large language model agents under the
author's direction and review, in sessions of **OpenAI Codex** and
**ChatGPT** and of **Anthropic Claude Code**: the agents were used in
developing, simplifying, and checking the arguments, and in preparing the
manuscript, the check scripts, and the Lean formalization. The author takes full responsibility for
the correctness and integrity of the results. See the corresponding
statement in the paper.

## License

MIT; see [`LICENSE`](LICENSE).
