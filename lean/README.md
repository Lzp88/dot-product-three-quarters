# Lean 4 formalization of Proposition 3.4

This directory contains a Lean 4 / mathlib proof of Proposition 3.4 of the
paper (the two-budget proposition): certificates at every place, a negative
gap of the summed correction matrix, and a bound `ρ` for the dimension of the
span of the matrices `W_ℓ` give

```
(1 - θ) n ≤ 14 C₁ C₂ ρ².
```

This is the step of the paper that produces the exponent `2` of the angular
rank theorem, and hence the exponent `3/4`.

## What is and is not verified

Verified (kernel-checked, no `sorry`):

* `AngularRank.two_budgets` — Proposition 3.4, with the existence of an
  Auerbach basis for the weighted `ℓ¹` norm as a hypothesis (`hAuerbach`).
  Auerbach's lemma is a classical result and is not proved here.
* `AngularRank.maximal_inequality` — Lemma 3.1, derived from the same
  hypothesis.
* `AngularRank.two_budgets_hypotheses_satisfiable` — an explicit instance
  (`n = 2`, one place) in which all hypotheses of `two_budgets` hold, so the
  proposition is not vacuous.

Not formalized: everything else in the paper. In particular the existence of
the certificates (Theorems 4.1 and 4.2, Sections 5 and 6), the assembly by
the product formula and the specialization lemma (Section 4), and the
reduction of the main theorem to the angular rank theorem (Sections 2 and 7).
The formalization shows that certificates with a gap imply the quadratic
bound; it does not show that certificates exist.

## Correspondence with the paper

| Paper | Lean |
| --- | --- |
| `m(W)`, `m₋(W)`, `Z(W)` (end of the introduction) | `matchingMax (fun i j => \|W i j\|)`, `matchingMax (fun i j => max (-(W i j)) 0)`, `zValue W`; attained or bounded by `matchingMax_attained`, `zValue_le`, `neg_quad_le_zValue` |
| Lemma 3.1 (maximal inequality) | `HasAuerbachBasis.exists_envelope`, `maximal_inequality_of_bound`, `maximal_inequality` |
| Definition 3.2 (certificate) | `Certificate` with fields `psd`, `defect_nonneg`, `conditional_pos`, `trace_le`, `joint_le` |
| `dim span {W_ℓ} ≤ ρ` | `((placeTable W).rank : ℝ) ≤ ρ`; `finrank_rowSpan_placeTable` identifies the rank with the dimension of the space `V` of the proof |
| Display (6) | `Budgets.trace_pos`, `Budgets.total_le_trace`, `Budgets.sum_abs_le_two_trace`, `Budgets.F_nonneg`, `Budgets.total_F_le_trace`, `Budgets.finrank_le` |
| Display (7), quadratic budget | `Budgets.hquad_mem`, `Budgets.hquad_L1`, `Budgets.quadratic_budget` |
| Display (8), joint budget | `Budgets.J_nonneg`, `Budgets.D_nonneg`, `Budgets.joint_budget` |
| Display (9) | `Budgets.pair_le` |
| Display (10), matching budget | `Budgets.hsigned_mem`, `Budgets.hsigned_L1`, `Budgets.matching_budget` |
| Summed trace inequality and the final chain | `Budgets.summed_trace`, `Budgets.trace_chain` |
| Proposition 3.4 | `two_budgets` |

Differences from the text of the paper, none of which changes the
mathematics:

* Places are indexed by `Fin m` and matrix indices by `Fin n`. A matching is
  a finite set of pairs with the smaller endpoint first.
* `ρ` is a real number with `1 ≤ ρ`; the paper applies the proposition with
  an integer.
* The proof never uses the symmetry of the matrices `W_ℓ`, which is a
  hypothesis of the statement as in the paper.
* The matching budget is proved in the division-free form
  `n M ≤ 2 ρ J`.
* Lemma 3.1 is used through the pointwise envelope of its proof.

The definitions and the statement of `two_budgets` were fixed before the
proof was written and were not changed afterwards, apart from narrowing the
imports.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain and the
mathlib revision are pinned by `lean-toolchain` and `lake-manifest.json`
(Lean 4.33.0, mathlib `v4.33.0`).

```
cd lean
lake exe cache get   # downloads prebuilt mathlib oleans
lake build
```

The build prints, from `AngularRank/Check.lean`,

```
'AngularRank.two_budgets' depends on axioms: [propext, Classical.choice, Quot.sound]
'AngularRank.maximal_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'AngularRank.two_budgets_hypotheses_satisfiable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

and no `sorry` warning.

## Files

```
AngularRank/Defs.lean        the definitions and the classical hypothesis
AngularRank/Basic.lean       matchings, the quantity Z, weighted sums
AngularRank/Maximal.lean     Lemma 3.1 from an Auerbach basis; rank of the table
AngularRank/Budgets.lean     displays (6), (7), (8)
AngularRank/Matching.lean    displays (9), (10)
AngularRank/TwoBudgets.lean  the final chain and Proposition 3.4
AngularRank/Example.lean     the hypotheses are satisfiable
AngularRank/Check.lean       axiom reports
```
