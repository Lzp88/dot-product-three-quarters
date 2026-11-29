# Lean 4 formalization

This directory contains a Lean 4 / mathlib formalization of the proofs of the
four theorems of the introduction of the paper.

* **Theorem 1.2** (the angular rank theorem) is proved with no hypothesis.
* **Theorem 1.1** (`|Λ(P)| ≥ c |P|^{3/4}`) is proved from two classical
  results that are not available in mathlib and are taken as hypotheses:
  the Szemerédi–Trotter theorem and Freiman's lemma.
* **Theorem 1.4** (rank and height: for the directions of integer vectors
  the rank enters linearly) is proved with no hypothesis.
* **Theorem 1.3** (rational directions: if every point is a nonnegative
  multiple of an integer vector with coordinates at most `X` in absolute
  value, in particular for such integer points, then
  `|Λ(P)| ≥ c |P| / log(2X)`, with `c = (log 3)/960`) is proved from
  Freiman's lemma alone; the Szemerédi–Trotter theorem is not used.

Everything else is proved here, including Auerbach's lemma, the two local
theorems (Theorems 4.1 and 4.2) and the specialization lemma (Lemma 4.3).
The product formula for number fields is taken from mathlib
(`NumberField.prod_abs_eq_one`).

## The final statements

`AngularRank/Statements.lean` imports mathlib and the five definition files
(`Defs`, `AssemblyDefs`, `RealDefs`, `MainDefs`, `IntegerDefs`) and nothing
else, and states the results as propositions:

```lean
/-- Theorem 1.2 of the paper: the angular rank theorem. -/
def AngularRankTheorem : Prop :=
  ∃ K : ℝ, ∀ (n : ℕ) (θ : Fin n → ℝ) (a : ℝ), 2 ≤ n → Function.Injective θ →
    (∀ i, a ≤ θ i ∧ θ i ≤ a + Real.pi / 6) →
    (n : ℝ) ≤ K * (mulRank (angleCosineSet θ) : ℝ) ^ 2

/-- Theorem 1.1 of the paper, from the Szemerédi–Trotter theorem and Freiman's
lemma. -/
def DistinctDotProducts : Prop :=
  ∀ C : ℝ, SzemerediTrotter C → FreimanLemma →
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
      c * (P.card : ℝ) ^ (3 / 4 : ℝ) ≤ ((dotSet P).card : ℝ)

/-- Theorem 1.4 of the paper: rank and height for the directions of integer
vectors. -/
def RankHeightInteger : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℤ), 2 ≤ n →
    BandConfiguration (RingHom.id ℝ)
      (fun i => dirX (a i) (b i)) (fun i => dirY (a i) (b i)) →
    (n : ℝ) * ((n : ℝ) - 1) * (Real.log 3 / 2) ≤
      5 * (mulRank (cosineSet (RingHom.id ℝ)
        (fun i => dirX (a i) (b i)) (fun i => dirY (a i) (b i))) : ℝ) *
        ∑ i, Real.log ((a i : ℝ) ^ 2 + (b i : ℝ) ^ 2)

/-- Theorem 1.3 of the paper (rational directions), from Freiman's lemma. -/
def DistinctDotProductsRationalDirections : Prop :=
  FreimanLemma →
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (ℝ × ℝ)) (B : ℝ), 2 ≤ P.card → 1 ≤ B →
      (∀ p ∈ P, ∃ (a b : ℤ) (s : ℝ), 0 ≤ s ∧ p = (s * (a : ℝ), s * (b : ℝ)) ∧
        |(a : ℝ)| ≤ B ∧ |(b : ℝ)| ≤ B) →
      c * (P.card : ℝ) ≤ ((dotSet P).card : ℝ) * Real.log (2 * B)
```

Here `dirX a b` and `dirY a b` are the coordinates of the unit vector in the
direction of the integer vector `(a, b)`. The file also contains
`DistinctDotProductsRational` (Theorem 1.1 for point sets with rational
coordinates) and `RationalSlopeBound` (Remark 4.4: `n ≤ 420 ρ²` for
directions of rational slope), and `DistinctDotProductsInteger`, a weaker
form of Theorem 1.3 for integer points with an additional factor
`log(2|P|)`, which was proved first. `AngularRank/Verify.lean` proves the
seven propositions:

| Proposition | Proof | Hypotheses |
| --- | --- | --- |
| `Statements.AngularRankTheorem` | `verified_angular_rank_theorem` | none |
| `Statements.RationalSlopeBound` | `verified_rational_slope_bound` | none |
| `Statements.DistinctDotProducts` | `verified_distinct_dot_products` | Szemerédi–Trotter, Freiman |
| `Statements.DistinctDotProductsRational` | `verified_distinct_dot_products_rational` | Szemerédi–Trotter, Freiman |
| `Statements.RankHeightInteger` | `verified_rank_height_integer` | none |
| `Statements.DistinctDotProductsRationalDirections` | `verified_distinct_dot_products_rational_directions` | Freiman |
| `Statements.DistinctDotProductsInteger` | `verified_distinct_dot_products_integer` | Freiman |

The two statements for rational directions and rational points do not use
Section 6 or Lemma 4.3: there the finite places suffice.

The definitions that the statements use:

```lean
def mulRank (S : Set ℝ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Real.log '' S))

def angleCosineSet {n : ℕ} (θ : Fin n → ℝ) : Set ℝ :=
  {t | ∃ i j, i ≠ j ∧ t = Real.cos (θ i - θ j)}

def dotSet (P : Finset (ℝ × ℝ)) : Finset ℝ :=
  (P ×ˢ P).image fun pq => pq.1.1 * pq.2.1 + pq.1.2 * pq.2.2
```

## The two hypotheses

Both are stated in `AngularRank/MainDefs.lean`:

```lean
def IsLine (l : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ l = {x | a * x.1 + b * x.2 = c}

/-- The Szemerédi–Trotter theorem, with its constant `C`. -/
def SzemerediTrotter (C : ℝ) : Prop :=
  ∀ (P : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))), (∀ l ∈ L, IsLine l) →
    (((P ×ˢ L).filter fun pl => pl.1 ∈ pl.2).card : ℝ) ≤
      C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) + P.card + L.card)

/-- Freiman's lemma (Tao–Vu, Lemma 5.13). -/
def FreimanLemma : Prop :=
  ∀ (r : ℕ) (A : Finset (Fin r → ℝ)), affineSpan ℝ (A : Set (Fin r → ℝ)) = ⊤ →
    ((r : ℝ) + 1) * A.card - (r : ℝ) * (r + 1) / 2 ≤ ((A + A).card : ℝ)
```

They are hypotheses of the theorems, not axioms: the axiom report of every
theorem lists only `propext`, `Classical.choice` and `Quot.sound`.

## What is not formalized

The remarks other than Remark 4.4, the examples of the introduction (the
cyclotomic directions, the grid, the conditional exponent
`(2β − 1)/(3β − 2)`), and the two classical results above.

## Correspondence with the paper

Names are relative to `AngularRank`. Those of Section 5 lie further inside
`LocalProjective` or `FiniteLocal`.

| Paper | Lean | File |
| --- | --- | --- |
| Section 2: removal of the origin, sectors, rays, display (5) | `Reduction.exists_sector`, `Reduction.Rays`, `Reduction.Rays.products` | `Rays.lean` |
| Lemma 2.1 (directional incidence bound) | `Reduction.directional_incidence_bound` | `DirectionalIncidence.lean` |
| Lemma 2.2 (weak form of Freiman's lemma) | `Reduction.weak_freiman` | `WeakFreiman.lean` |
| Lemma 2.3 (dot products pay for rank) | `Reduction.dot_products_pay_for_rank` | `RankCost.lean` |
| Lemma 2.4 (prefix sum) | `Reduction.prefix_sum` | `PrefixSum.lean` |
| `m(W)`, `m₋(W)`, `Z(W)`; Definition 3.2 | `matchingMax`, `zValue`, `Certificate` | `Defs.lean`, `Basic.lean` |
| Auerbach's lemma | `auerbachLemma` | `Auerbach.lean` |
| Lemma 3.1 (maximal inequality) | `maximal_inequality` | `Maximal.lean` |
| Lemma 3.3 (spreading) | `spreading` | `Spreading.lean` |
| Proposition 3.4 (two budgets), displays (6) to (10) | `two_budgets`, `Budgets.*` | `Budgets.lean`, `Matching.lean`, `TwoBudgets.lean` |
| Lemma 3.5 (signed forests) | `SignedForest.signed_forests` | `Forest.lean` |
| Lemma 3.6 (projection to the indices) | `SignedForest.projection` | `Forest.lean` |
| Section 4, setup: unit vectors in the band | `BandConfiguration`, `cosL`, `detL` | `AssemblyDefs.lean`, `Places.lean` |
| Displays (14), (15), (16) | `log_product_formula_on`, `Assembly.neg_weighted_cosine`, `BandConfiguration.embeddingZ_formulas` | `Places.lean`, `AssemblyProof.lean` |
| "The gap", display (17); "The dimension" | `Assembly.correction_gap`, `BandConfiguration.rank_place_evaluations` | `AssemblyProof.lean`, `RankBound.lean` |
| Section 4.3 (algebraic coordinates) | `angular_rank_algebraic` | `Assembly.lean` |
| Lemma 4.3 (finite exact specialization) | `specializationLemma` | `SpecializationProof.lean`, `Specialization*.lean` |
| Section 4.4, proof of Theorem 1.2 | `Specialization.exists_relations`, `Specialization.algebraic_configuration`, `angular_rank_band`, `angular_rank` | `CosineRelations.lean`, `Specialization.lean`, `Real.lean` |
| Remark 4.4 | `angular_rank_totally_real`, `angular_rank_rational_slope` | `TotallyRealPlaces.lean`, `RationalCoordinates.lean`, `RationalSlopes.lean` |
| Section 5: primitive vectors, classes, Lemma 5.1 | `Point.rel_iff_det`, `twist_cls_eq`, `primitive_power`, `finite_log_eq` | `LocalProjective.lean`, `LocalValuation.lean` |
| Lemma 5.2 (levels), the forest of mixed orbits | `Tower.levels_counts`, `Tower.common_endpoints`, `Tower.forest` | `LocalTower.lean`, `LocalLevels.lean`, `LocalTreeMetric.lean`, `LocalHistory.lean` |
| `W = C − K`, the gap, the certificate | `Tower.W_eq`, `Tower.gap`, `Tower.certificate`, `Certificate.scale_zero` | `LocalCertificate.lean`, `FiniteScaling.lean` |
| Theorem 4.1 | `finitePlaceCertificates` | `FiniteConstruction.lean`, `FinitePlaces.lean` |
| Section 6.1: the random grid | `Grid.uniform_sameCell`, `Grid.nested_cells`, `Grid.sameCell_probability`, `Grid.phase_integral` | `GridShift.lean`, `GridNested.lean`, `GridProfile.lean`, `GridPlane.lean`, `GridPhase.lean` |
| Lemma 6.1 (the grid represents the logarithm) | `Grid.grid_log_trunc`, `Grid.grid_log_diff` | `GridLog.lean` |
| Section 6.2: the correction matrix, Lemma 6.2 | `Grid.correction`, `Grid.mass_eq_expected_count`, `Grid.kernel_identities` | `GridOccupied.lean`, `GridKernel.lean` |
| Section 6.3: the Whitney forest, Lemmas 6.4 and 6.5 | `Whitney.forest_and_grid`, `Whitney.forest_and_W` | `Whitney*.lean` |
| Lemma 6.6 (opposite mass and root occupancy) | `Whitney.opposite_mass_root_occupancy` | `WhitneyOccupancy.lean`, `WhitneyAnnuli.lean`, `WhitneyPacking.lean` |
| Theorem 4.2 | `exists_infinitePlaceCertificates` | `WhitneyCertificate.lean`, `InfinitePlaces.lean` |
| Section 7 | `distinct_dot_products_of_rank_bound` | `Reduction.lean` |
| Theorems 1.1 and 1.2 | `distinct_dot_products`, `angular_rank_theorem` | `MainTheorem.lean` |
| Theorem 1.1 for rational points | `distinct_dot_products_rational` | `RationalPoints.lean` |
| Proposition 8.1 (one budget), with defect zero | `Budgets.gap_trace`, `Budgets.zero_defect_budget` | `ZeroDefectBudget.lean` |
| Theorem 1.4 (rank and height) | `IntegerHeight.local_matching`, `IntegerHeight.sum_matching`, `IntegerHeight.rank_bound`, `rank_height_integer` | `IntegerHeights.lean`, `IntegerRank.lean`, `IntegerPoints.lean` |
| Lemma 8.2 (weighted rank cost) | `Reduction.weighted_rank_cost` | `RankIncrements.lean`, `WeightedPalette.lean`, `WeightedRankCost.lean` |
| Theorem 1.3 (rational directions) | `Reduction.rational_direction_sector`, `distinct_dot_products_rational_directions`, `distinct_dot_products_integer_log` | `RationalRayHeights.lean`, `RationalDirections.lean` |
| Integer points with two logarithms (first version) | `Reduction.integer_sector_sum`, `distinct_dot_products_integer` | `IntegerPrefix.lean`, `IntegerPoints.lean` |

## Constants

The constants are explicit. Theorem 4.1 holds with `(1/2, 5/2, 6)`, as in
the paper. The constant of Theorem 4.2 obtained here is
`Whitney.certificateConstant ≈ 1.7 · 10¹³`, and Theorem 1.2 holds with
`K = 28 · max(5/2, C) · max(6, C)`. In the reduction, with the constant `C`
of the Szemerédi–Trotter theorem and a rank bound `n ≤ K ρ²`, one gets
`c = 1 / (24^{3/4} √(A B))` with `A = (3 max(1, C))²` and
`B = 4 √(max(1, K))`. For directions of rational slope `K = 420`.
Theorem 1.3 holds with `c = (log 3)/960`: in a sector with `S` points the
proof gives `(log 3)/2 · S ≤ 20 t log(2X)`, and the choice of the sector
costs `24`. The first version for integer points, with two logarithms, has
`c = 1/5760`.

## Differences from the text of the paper

None of these changes the mathematics.

Section 2:

* Finite point sets are `Finset (ℝ × ℝ)`. The sector is chosen with the
  complex argument, and the rays are sorted by occupancy when they are
  constructed.
* In Lemma 2.3 both coset counts take place in additive groups of
  logarithms, and the conclusion is stated as `(ρ + 2) h ≤ 2 |T|`.
* The reduction theorem carries a property `S` of directions that is
  invariant under positive scaling. With `S` true it is the passage from
  Theorem 1.2 to Theorem 1.1; with `S` the property of being parallel to an
  integer vector it gives the statement for rational points.

Section 3:

* Places are indexed by `Fin m` and matrix indices by `Fin n`. A matching is
  a finite set of pairs with the smaller endpoint first.
* In Proposition 3.4, `ρ` is a real number with `1 ≤ ρ`; the proof never
  uses the symmetry of the matrices `W_ℓ`; the matching budget is proved in
  the division-free form `n M ≤ 2 ρ J`; Lemma 3.1 is used through the
  pointwise envelope of its proof.
* A signed forest stores its signs as the set of positive labels, and a
  pairing as a set of pairs oriented from the positive to the negative
  element.
* In Lemma 3.6 the random priorities are a uniformly distributed order of
  the matching edges, and the random root signs are averaged over the
  finitely many sign assignments.

Section 4:

* A finite place `v` is used with weight one and the matrix
  `-log |c_ij|_v = (log N𝔭) ord_𝔭(c_ij)`, instead of weight `log N𝔭` and
  the matrix `ord_𝔭(c_ij)`. The two conventions are equivalent because the
  conditions of a certificate with defect zero are homogeneous
  (`Certificate.scale_zero`). In this normalization the bound of Theorem 4.1
  reads `Q_ij ≤ log |c_ij|_v - log |Δ_ij|_v`.
* An infinite place is used once, with weight `1` or `2`, instead of
  counting the two embeddings of a complex place separately.
* The setup is a number field `L` with a ring homomorphism `σ₀ : L →+* ℝ`
  and the band `√3/2 ≤ σ₀(c_ij) < 1` for `i ≠ j`; the paper takes `L ⊂ ℝ`.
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
* In Section 4.4, Lemma 4.3 is applied with the whole space as the
  neighborhood. `angular_rank_band` is the theorem for unit vectors in the
  band; `angular_rank` derives the band from the hypothesis on the angles.
* Lemma 4.3 is proved along the route of the paper
  (`FiniteSpecialization.exists_local_model`, `common_denominator`,
  `localize_model`, `nearby_root`, `fiber_solution`). The field `ℚ(t)` is
  the subfield of `ℚ(x)` generated by the transcendence basis, and the
  identities `H_k(R) = P U_k` are established over the localization
  `ℚ[T, 1/B]`, whose evaluation at `t` is injective by algebraic
  independence. The case in which all coordinates are algebraic is treated
  first.

Section 8:

* Proposition 8.1 is formalized for certificates with defect zero, which is
  the case used; the factor `n` of the matching budget is cancelled before
  the heights are inserted.
* The local height of a direction at a finite place is
  `log max(1, |x_i|_v, |y_i|_v)`, bounded through `N_i x_i² = a_i²` and
  `N_i y_i² = b_i²`; this also covers a zero coordinate. The vectors need not
  be primitive.
* Lemma 8.2 is proved without choosing coset representatives: within each
  prefix the generators of the first row and then the products of the pins
  are adjoined to a rational span, every independent insertion contributes a
  fresh block of dot products, and one summation by parts handles both the
  increases of the dimension and the identity
  `Σ_j (h_j − h_{j+1})(j − 1) = S − h_1`.

Section 5:

* The forest stores the occupied orbits up to a finite cutoff that is
  proved to suffice, and counts repeated nodes by their multiplicity.
* Primitive vectors are obtained by rescaling by a local unit after choosing
  a coordinate of greatest absolute value, which covers zero coordinates
  and coordinates with denominators.

Section 6:

* The offsets of the random grid at all scales are realized by the Haar
  probability measure on the compact group of sequences in the circle with
  `u_k = 2 u_{k+1}`; this is the binary construction of the paper in circle
  coordinates. Each offset is uniform, and the grids are nested.
* Expectations are integrals over this probability space, over a uniform
  rotation, and over the phase of the scale.
* The correction matrix groups the cells by the exact set of signed points
  they contain.

## How the statements were fixed

The five definition files, and the statements of the main theorems
(Proposition 3.4, Auerbach's lemma, Theorems 4.1 and 4.2, Lemma 4.3, the
theorems of Sections 4.3 and 4.4, Remark 4.4, the reduction, Theorems 1.3
and 1.4, and the final theorems), were written before their proofs and were
not changed
afterwards, apart from imports. The statements of the intermediate lemmas
were written together with their proofs. `Statements.lean` and
`Verify.lean` make the final statements independent of every proof file.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain and the
mathlib revision are pinned by `lean-toolchain` and `lake-manifest.json`
(Lean 4.33.0, mathlib `v4.33.0`).

```
cd lean
lake exe cache get   # downloads prebuilt mathlib oleans
lake build
```

The build prints the axiom reports of `AngularRank/Check.lean`, which are
recorded in `AXIOMS.txt`; each of them is

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

and there is no `sorry` warning.

## Files

```
AngularRank/Statements.lean, Verify.lean, Check.lean   final statements and axiom reports
AngularRank/Defs.lean, AssemblyDefs.lean, RealDefs.lean, MainDefs.lean, IntegerDefs.lean   definitions
AngularRank/Rays.lean … Reduction.lean, RationalPoints.lean, MainTheorem.lean   Sections 2 and 7
AngularRank/Basic.lean … TwoBudgets.lean, Auerbach.lean, Spreading.lean, Forest.lean, Example.lean   Section 3
AngularRank/Places.lean … Real.lean, Specialization*.lean, CosineRelations.lean, RationalSlopes.lean   Section 4
AngularRank/Local*.lean, Finite*.lean   Section 5
AngularRank/Grid*.lean, Whitney*.lean, InfinitePlaces.lean   Section 6
AngularRank/ZeroDefectBudget.lean, Integer*.lean, RankIncrements.lean, Weighted*.lean, Rational{RayHeights,Directions}.lean   Section 8
```
