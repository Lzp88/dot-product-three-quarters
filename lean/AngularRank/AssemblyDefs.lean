import AngularRank.Defs
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Statements for the assembly of the angular rank theorem

This file fixes the statement side of Section 4.3 of the paper: the angular
rank theorem for directions with coordinates in a number field, deduced from
the two local theorems, the two-budget proposition and the product formula.

The two local theorems (Theorems 4.1 and 4.2 of the paper) and Auerbach's
lemma enter as hypotheses. They are stated here as propositions.

Normalization at the finite places. The paper uses the matrix
`W_𝔭(i, j) = ord_𝔭(c_ij)` with weight `μ_𝔭 = log N𝔭`. Here a finite place `v`
is used with weight one and the matrix `-log |c_ij|_v = (log N𝔭) ord_𝔭(c_ij)`,
where `|·|_v` is the normalized absolute value of the product formula. The two
conventions are equivalent, because the conditions of a certificate with
defect zero are homogeneous: `(Q, 0)` is a certificate for `W` if and only if
`(μ Q, 0)` is a certificate for `μ W`, for every `μ > 0`.

Normalization at the infinite places. The paper counts the two embeddings of
a complex place separately, each with weight one. Here an infinite place `w`
is used once, with weight `w.mult`.
-/

namespace AngularRank

open NumberField

noncomputable section

/-- The multiplicative rank of a set of positive real numbers: the dimension
over `ℚ` of the rational span of their logarithms. -/
def mulRank (S : Set ℝ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Real.log '' S))

/-- Auerbach's lemma for all weighted `ℓ¹` norms on finite-dimensional
coordinate spaces. -/
def AuerbachLemma : Prop :=
  ∀ (m : ℕ) (μ : Fin m → ℝ), (∀ l, 0 < μ l) →
    ∀ V : Submodule ℝ (Fin m → ℝ), HasAuerbachBasis μ V

section Field

variable {L : Type*} [Field L] {n : ℕ}

/-- The cosine `c_ij = u_i · u_j` of the vectors `u_i = (x_i, y_i)`. -/
def cosL (x y : Fin n → L) (i j : Fin n) : L :=
  x i * x j + y i * y j

/-- The determinant `Δ_ij = det(u_i, u_j)`. -/
def detL (x y : Fin n → L) (i j : Fin n) : L :=
  x i * y j - y i * x j

end Field

/-- The hypotheses of Section 4 on `n` vectors `(x_i, y_i)` with coordinates in
a field `L` with a real embedding `σ₀`: they are unit vectors, and their
pairwise cosines lie in the band `[√3/2, 1)` at `σ₀`. For unit vectors this
is equivalent to: the vectors are distinct and their angles lie in an
interval of width at most `π/6`. -/
structure BandConfiguration {L : Type*} [Field L] {n : ℕ} (σ₀ : L →+* ℝ)
    (x y : Fin n → L) : Prop where
  /-- Each `(x_i, y_i)` is a unit vector. -/
  unit : ∀ i, x i ^ 2 + y i ^ 2 = 1
  /-- The cosines of distinct vectors lie in `[√3/2, 1)`. -/
  band : ∀ i j, i ≠ j →
    Real.sqrt 3 / 2 ≤ σ₀ (cosL x y i j) ∧ σ₀ (cosL x y i j) < 1

/-- The matrix of a finite place `v`: zero on the diagonal and
`-log |c_ij|_v` off the diagonal. In the notation of the paper this is
`μ_𝔭 W_𝔭`. -/
def finiteW {L : Type*} [Field L] [NumberField L] {n : ℕ}
    (x y : Fin n → L) (v : FinitePlace L) : Mat n :=
  fun i j => if i = j then 0 else -Real.log (v (cosL x y i j))

/-- **Theorem 4.1 as a hypothesis.** For a band configuration over a number
field, every finite place has a certificate with defect zero and constants
`(1/2, 5/2, 6)` whose off-diagonal entries are at most
`log |c_ij|_v - log |Δ_ij|_v`, and all but finitely many places have zero
matrix and zero correction. (In the paper: `Q_ij ≤ ord_𝔭(Δ_ij) - ord_𝔭(c_ij)`,
before multiplication by `log N𝔭`.) -/
def FinitePlaceCertificates : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (σ₀ : L →+* ℝ)
    (x y : Fin n → L), 2 ≤ n → BandConfiguration σ₀ x y →
    ∃ Q : FinitePlace L → Mat n,
      (∀ v, Certificate (finiteW x y v) (Q v) 0 (1 / 2) (5 / 2) 6) ∧
      (∀ v i j, i ≠ j →
        Q v i j ≤ Real.log (v (cosL x y i j)) - Real.log (v (detL x y i j))) ∧
      {v | finiteW x y v ≠ 0 ∨ Q v ≠ 0}.Finite

/-- The matrix `W` of Theorem 4.2 for complex numbers `z_i`. -/
def planarW {n : ℕ} (z : Fin n → ℂ) : Mat n :=
  fun i j => if i = j then 0 else
    Real.log (2 * Real.sqrt (‖z i‖ * ‖z j‖) / ‖z i + z j‖)

/-- **Theorem 4.2 as a hypothesis**, with its absolute constant `C`: if the
`2n` numbers `±z_i` are distinct and nonzero, there is a correction matrix
with off-diagonal entries `log |(z_i + z_j)/(z_i - z_j)|` such that `(Q, 1)`
is a certificate for `planarW z` with constants `(1/2, C, C)`. -/
def InfinitePlaceCertificates (C : ℝ) : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), 2 ≤ n → (∀ i, z i ≠ 0) →
    (∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) →
    ∃ Q : Mat n,
      (∀ i j, i ≠ j → Q i j = Real.log (‖z i + z j‖ / ‖z i - z j‖)) ∧
      Certificate (planarW z) Q 1 (1 / 2) C C

/-- The set of cosines of distinct vectors, as real numbers. -/
def cosineSet {L : Type*} [Field L] {n : ℕ} (σ₀ : L →+* ℝ) (x y : Fin n → L) :
    Set ℝ :=
  {t | ∃ i j, i ≠ j ∧ t = σ₀ (cosL x y i j)}

end

end AngularRank
