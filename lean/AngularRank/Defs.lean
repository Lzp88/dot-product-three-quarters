import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Definitions for the two-budget proposition

This file fixes the statement side of Proposition 3.4 of the paper
*Distinct dot products and the multiplicative rank of directions*:

* the quantities `m(W)`, `m₋(W)` and `Z(W)` defined at the end of the
  introduction;
* the certificates of Definition 3.2;
* the classical input used through Lemma 3.1, namely an Auerbach basis of a
  finite-dimensional space with a weighted `ℓ¹` norm.

Places are indexed by `Fin m` and matrix indices by `Fin n`.
-/

namespace AngularRank

open scoped BigOperators

noncomputable section

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The quadratic form `vᵀ A v`. -/
def quad {n : ℕ} (A : Mat n) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (A.mulVec v)

/-- The sum of all entries of `A`, over ordered pairs including the diagonal.
It equals `𝟙ᵀ A 𝟙`. -/
def total {n : ℕ} (A : Mat n) : ℝ :=
  ∑ i, ∑ j, A i j

/-- A matching of `Fin n`, given by its edges written with the smaller endpoint
first: every vertex lies on at most one edge. The empty matching is allowed. -/
def IsMatching {n : ℕ} (edges : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ edges, e.1 < e.2) ∧
    ∀ i : Fin n, (edges.filter fun e => e.1 = i ∨ e.2 = i).card ≤ 1

/-- The maximum, over all matchings, of the sum of the edge weights.
With `weight i j = |W i j|` this is `m(W)`, and with
`weight i j = max (-(W i j)) 0` it is `m₋(W)`. -/
def matchingMax {n : ℕ} (weight : Fin n → Fin n → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ edges : Finset (Fin n × Fin n),
    IsMatching edges ∧ s = ∑ e ∈ edges, weight e.1 e.2}

/-- `Z(W) = max {-vᵀ W v : 𝟙ᵀ v = 0, |vᵢ| ≤ 1}`. -/
def zValue {n : ℕ} (W : Mat n) : ℝ :=
  sSup {s : ℝ | ∃ v : Fin n → ℝ,
    (∑ i, v i) = 0 ∧ (∀ i, |v i| ≤ 1) ∧ s = -(quad W v)}

/-- Definition 3.2: `(Q, δ)` is a certificate for `W` with constants
`(θ, C₁, C₂)`. Here `total Q` is the quantity `E = 𝟙ᵀ Q 𝟙`. The conditions that
`W` is symmetric with zero diagonal and that `0 ≤ θ < 1`, `C₁, C₂ ≥ 1` are
hypotheses of the proposition. -/
structure Certificate {n : ℕ} (W Q : Mat n) (δ θ C₁ C₂ : ℝ) : Prop where
  /-- `Q` is positive semidefinite. -/
  psd : Q.PosSemidef
  /-- The defect is nonnegative. -/
  defect_nonneg : 0 ≤ δ
  /-- `W + Q/2` is positive semidefinite on zero-sum vectors. -/
  conditional_pos : ∀ v : Fin n → ℝ, (∑ i, v i) = 0 →
    0 ≤ quad W v + quad Q v / 2
  /-- The trace estimate `tr Q ≤ θ E + C₁ m(W) + C₁ n δ`. -/
  trace_le : Q.trace ≤ θ * total Q +
    C₁ * matchingMax (fun i j => |W i j|) + C₁ * (n : ℝ) * δ
  /-- The joint estimate `n m₋(W) + n² δ + 3 ∑ W ≤ C₂ (E + Z(W))`. -/
  joint_le : (n : ℝ) * matchingMax (fun i j => max (-(W i j)) 0) +
    (n : ℝ) ^ 2 * δ + 3 * total W ≤ C₂ * (total Q + zValue W)

/-- The weighted sum `∑ μ_ℓ A_ℓ` of a family of matrices. -/
def weightedSum {m n : ℕ} (μ : Fin m → ℝ) (A : Fin m → Mat n) : Mat n :=
  ∑ l, μ l • A l

/-- The table of the family `W`: its columns are the vectorized matrices `W_ℓ`,
and its rows are the functions `ℓ ↦ W_ℓ(i, j)`. Its rank is the dimension of the
span of the `W_ℓ`. -/
def placeTable {m n : ℕ} (W : Fin m → Mat n) :
    Matrix (Fin n × Fin n) (Fin m) ℝ :=
  fun ij l => W l ij.1 ij.2

/-- The weighted `ℓ¹` norm `∑ μ_ℓ |x_ℓ|`. -/
def weightedL1 {m : ℕ} (μ x : Fin m → ℝ) : ℝ :=
  ∑ l, μ l * |x l|

/-- Auerbach's lemma for the subspace `V` with the weighted `ℓ¹` norm: a basis
of unit vectors all of whose coordinate functionals have norm at most one.
This is the only classical result taken as a hypothesis. -/
def HasAuerbachBasis {m : ℕ} (μ : Fin m → ℝ)
    (V : Submodule ℝ (Fin m → ℝ)) : Prop :=
  ∃ e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
    (∀ k, weightedL1 μ (e k : Fin m → ℝ) = 1) ∧
    ∀ (x : V) (k : Fin (Module.finrank ℝ V)),
      |e.repr x k| ≤ weightedL1 μ (x : Fin m → ℝ)

end

end AngularRank
