# Lean 4 formalization

This directory contains a Lean 4 / mathlib formalization of two parts of the
paper.

1. **Proposition 3.4** (the two-budget proposition): certificates at every
   place, a negative gap of the summed correction matrix, and a bound `ρ` for
   the dimension of the span of the matrices `W_ℓ` give

   ```
   (1 - θ) n ≤ 14 C₁ C₂ ρ².
   ```

   This is the step that produces the exponent `2` of the angular rank
   theorem, and hence the exponent `3/4`.

2. **The deduction of Theorem 1.2 in Section 4**: the angular rank theorem
   follows from the two local theorems (Theorems 4.1 and 4.2), Proposition
   3.4, the product formula, and the specialization lemma (Lemma 4.3), with
   the explicit constant

   ```
   n ≤ 28 · max(5/2, C) · max(6, C) · ρ²,
   ```

   where `C` is the constant of Theorem 4.2.

## What is and is not verified

Verified (kernel-checked, no `sorry`):

* `AngularRank.two_budgets` — Proposition 3.4, with the existence of an
  Auerbach basis for the weighted `ℓ¹` norm as a hypothesis.
* `AngularRank.maximal_inequality` — Lemma 3.1, derived from the same
  hypothesis.
* `AngularRank.two_budgets_hypotheses_satisfiable` — an explicit instance
  (`n = 2`, one place) in which all hypotheses of `two_budgets` hold, so the
  proposition is not vacuous.
* `AngularRank.angular_rank_algebraic` — Section 4.3: the angular rank
  theorem for unit vectors with coordinates in a number field.
* `AngularRank.angular_rank_band` and `AngularRank.angular_rank` — Section
  4.4: the theorem for arbitrary real unit vectors, and Theorem 1.2 as
  stated in the paper, with the angles.

The last three theorems take four results as hypotheses. Each is stated as a
proposition in Lean and is not proved here:

| Hypothesis | Statement | Where it is proved |
| --- | --- | --- |
| `AuerbachLemma` | Auerbach's lemma for weighted `ℓ¹` norms | classical |
| `FinitePlaceCertificates` | Theorem 4.1 (finite places) | Section 5 of the paper |
| `InfinitePlaceCertificates C` | Theorem 4.2 (infinite places), with its constant `C` | Section 6 of the paper |
| `SpecializationLemma` | Lemma 4.3 (finite exact specialization) | Section 4.4 of the paper |

The product formula is not a hypothesis; it is taken from mathlib
(`NumberField.prod_abs_eq_one`).

Not formalized: the proofs of Theorems 4.1 and 4.2 (Sections 5 and 6, which
use Lemmas 3.3, 3.5 and 3.6), the proof of Lemma 4.3, Auerbach's lemma, and
the reduction of the main theorem to the angular rank theorem (Sections 2
and 7). The formalization shows that the two local theorems imply the
angular rank theorem; it does not show that the local theorems hold. Unlike
the hypotheses of `two_budgets`, the four hypotheses above are not shown to
be satisfiable in Lean: this rests on the proofs in the paper.

## Theorem 1.2 in Lean

```lean
def mulRank (S : Set ℝ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Real.log '' S))

def angleCosineSet {n : ℕ} (θ : Fin n → ℝ) : Set ℝ :=
  {t | ∃ i j, i ≠ j ∧ t = Real.cos (θ i - θ j)}

theorem angular_rank {C : ℝ}
    (hAuerbach : AuerbachLemma)
    (hFinite : FinitePlaceCertificates)
    (hInfinite : InfinitePlaceCertificates C)
    (hSpecialization : SpecializationLemma)
    {n : ℕ} (hn : 2 ≤ n) (θ : Fin n → ℝ) (a : ℝ)
    (hdistinct : Function.Injective θ)
    (harc : ∀ i, a ≤ θ i ∧ θ i ≤ a + Real.pi / 6) :
    (n : ℝ) ≤ 28 * max (5 / 2) C * max 6 C *
      (mulRank (angleCosineSet θ) : ℝ) ^ 2
```

The hypotheses are in `AngularRank/AssemblyDefs.lean` and
`AngularRank/RealDefs.lean`.

## Correspondence with the paper

Proposition 3.4:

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

Section 4:

| Paper | Lean |
| --- | --- |
| Setup of Section 4: unit vectors, the band, `c_ij`, `Δ_ij` | `BandConfiguration`, `cosL`, `detL`; `BandConfiguration.det_sq`, `cos_ne_zero`, `det_ne_zero`, `neg_log_cos_bounds`, `log_cos_div_abs_det_ge`, `band_gap_constants` |
| Multiplicative rank of the cosines | `mulRank (cosineSet σ₀ x y)` |
| The places other than `σ₀` and their weights | `Assembly.PlaceIndex`, `Assembly.weight`, `Assembly.abv`, `distinguishedPlace` |
| Display (14), product formula | `NumberField.prod_abs_eq_one` (mathlib), `log_product_formula_erase`, `log_product_formula_on`, `Assembly.sum_place_log` |
| Display (15) | `Assembly.neg_weighted_cosine` |
| Display (16) and the matrix `W_σ` | `embeddingZ`, `BandConfiguration.embeddingZ_formulas`, `embeddingZ_ne_zero`, `embeddingZ_distinct`, `norm_embeddingZ_ratio`, `log_embeddingZ_ratio`, `planarW_embeddingZ` |
| Theorem 4.1, Theorem 4.2 | hypotheses `FinitePlaceCertificates`, `InfinitePlaceCertificates C` |
| Common constants `(1/2, C₁, C₂)` | `Certificate.mono`, `Assembly.local_correction` |
| "The gap", display (17) | `Assembly.exists_place_support`, `Assembly.correction_gap` |
| "The dimension" | `neg_log_abv_mul`, `BandConfiguration.rank_place_evaluations`, `BandConfiguration.one_le_mulRank` |
| End of Section 4.3 | `angular_rank_algebraic` |
| Lemma 4.3 | hypothesis `SpecializationLemma` |
| Relations among the cosines | `Specialization.Relation`, `Specialization.exists_relations`, `Specialization.mulRank_le_of_relations` |
| Specialization of the configuration | `Specialization.algebraic_configuration`, `Specialization.coordinate_field` |
| Proof of Theorem 1.2 | `angular_rank_band`, `angular_rank` |

## Differences from the text of the paper

None of these changes the mathematics.

Proposition 3.4:

* Places are indexed by `Fin m` and matrix indices by `Fin n`. A matching is
  a finite set of pairs with the smaller endpoint first.
* `ρ` is a real number with `1 ≤ ρ`; the paper applies the proposition with
  an integer.
* The proof never uses the symmetry of the matrices `W_ℓ`, which is a
  hypothesis of the statement as in the paper.
* The matching budget is proved in the division-free form
  `n M ≤ 2 ρ J`.
* Lemma 3.1 is used through the pointwise envelope of its proof.

Section 4.3:

* A finite place `v` is used with weight one and the matrix
  `-log |c_ij|_v = (log N𝔭) ord_𝔭(c_ij)`, instead of weight `log N𝔭` and
  the matrix `ord_𝔭(c_ij)`. The two conventions are equivalent because the
  conditions of a certificate with defect zero are homogeneous. In this
  normalization the bound of Theorem 4.1 reads
  `Q_ij ≤ log |c_ij|_v - log |Δ_ij|_v`.
* An infinite place is used once, with weight `1` or `2`, instead of
  counting the two embeddings of a complex place separately.
* The setup is a number field `L` with a ring homomorphism `σ₀ : L →+* ℝ`
  and the band condition `√3/2 ≤ σ₀(c_ij) < 1` for `i ≠ j`. For unit vectors
  this is equivalent to: the vectors are distinct and their angles lie in
  an interval of width at most `π/6`.
* The finite set of places contains, besides the places where the local
  matrices are not both zero, the finitely many places where
  `log |c_ij|_v` or `log |c_ij / Δ_ij|_v` is nonzero for some `i ≠ j`. This
  is the sentence of the paper that the bound for the correction also holds
  at the omitted primes.
* Proposition 3.4 is applied with `b = 1`; the paper notes the sharper
  `b < 1/3`, which is not needed.
* In "The dimension", integer relations among the logarithms of the cosines
  are transferred to the rows of the table of the matrices `W_ℓ`, without
  choosing generators of the group.

Section 4.4:

* The relations are taken among the cosines themselves: choose cosines
  whose logarithms form a basis of the rational span of all `log c_ij`;
  then for each pair there are integers `N > 0` and `a_k` with
  `c_ij^N ∏ g_k^{max(-a_k, 0)} = ∏ g_k^{max(a_k, 0)}`. The paper takes a
  basis of the group generated by the cosines. After specialization the new
  logarithms lie in the span of at most `ρ` of them in either version.
* The specialized tuple consists of the `2n` coordinates only; the cosines
  are polynomials in them. Lemma 4.3 is applied once, with the whole space
  as the neighborhood.
* The algebraic case is stated with the band condition, so the proof does
  not need the remark of the paper that the specialized vectors lie again
  in an arc of width `π/6`.

The definitions and the statements of the six theorems listed above were
fixed before the proofs were written and were not changed afterwards, apart
from imports.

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
'AngularRank.angular_rank_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound]
'AngularRank.angular_rank_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'AngularRank.angular_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

and no `sorry` warning.

## Files

```
AngularRank/Defs.lean             definitions for Proposition 3.4; Auerbach bases
AngularRank/Basic.lean            matchings, the quantity Z, weighted sums
AngularRank/Maximal.lean          Lemma 3.1 from an Auerbach basis; rank of the table
AngularRank/Budgets.lean          displays (6), (7), (8)
AngularRank/Matching.lean         displays (9), (10)
AngularRank/TwoBudgets.lean       the final chain and Proposition 3.4
AngularRank/Example.lean          the hypotheses of Proposition 3.4 are satisfiable
AngularRank/AssemblyDefs.lean     definitions for Section 4; Theorems 4.1, 4.2 as hypotheses
AngularRank/CertificateMono.lean  certificates with larger constants
AngularRank/Places.lean           the band, display (16), the product formula
AngularRank/RankBound.lean        "The dimension"
AngularRank/AssemblyProof.lean    the family of places, displays (15), (17)
AngularRank/Assembly.lean         Section 4.3: algebraic coordinates
AngularRank/RealDefs.lean         Lemma 4.3 as a hypothesis
AngularRank/CosineRelations.lean  monomial relations among the cosines
AngularRank/Specialization.lean   the specialized configuration and its field
AngularRank/Real.lean             Section 4.4 and Theorem 1.2
AngularRank/Check.lean            axiom reports
```
