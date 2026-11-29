import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Equally spaced directions: common definitions

Notation for the proof of the theorem on equally spaced directions. Write
`z = e^{2iα}`. Then `cos² (k α) = (1 + z ^ k)² / (4 z ^ k)`, so the cosines
are governed by the numbers `1 + z ^ k`. For an odd prime `p` the alternating
sum `A_p = 1 - z + z² - ⋯ + z ^ (p - 1)` is the value at `z` of the cyclotomic
polynomial `Φ_{2p}` and satisfies `(1 + z) * A_p = 1 + z ^ p`; it equals
`(1 + z ^ p) / (1 + z)` when `1 + z ≠ 0`.
-/

namespace AngularRank
namespace EquallySpaced

/-- The primes `p` with `m / 2 < p < m`. -/
def dyadicPrimes (m : ℕ) : Finset ℕ :=
  (Finset.range m).filter fun p => p.Prime ∧ m < 2 * p

theorem mem_dyadicPrimes {m p : ℕ} :
    p ∈ dyadicPrimes m ↔ p < m ∧ p.Prime ∧ m < 2 * p := by
  simp [dyadicPrimes]

/-- For `m ≥ 4` the primes between `m / 2` and `m` are odd. -/
theorem ne_two_of_mem_dyadicPrimes {m p : ℕ} (hm : 4 ≤ m) (hp : p ∈ dyadicPrimes m) :
    p ≠ 2 := by
  have h := (mem_dyadicPrimes.mp hp).2.2
  omega

/-- A function on a field which is additive on products of nonzero elements,
such as the logarithm of an absolute value. -/
def IsLogHom {K : Type*} [Field K] (φ : K → ℝ) : Prop :=
  ∀ a b : K, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b

/-- The alternating geometric sum `1 - w + w² - ⋯` with `p` terms. For odd `p`
it satisfies `(1 + w) * altSum w p = 1 + w ^ p`, and for an odd prime `p` it is
the value at `w` of the cyclotomic polynomial `Φ_{2p}`. -/
def altSum {R : Type*} [Ring R] (w : R) (p : ℕ) : R :=
  ∑ j ∈ Finset.range p, (-w) ^ j

/-- Reflection of the exterior of the closed unit disk into the disk. -/
noncomputable def reflect (x : ℂ) : ℂ :=
  if ‖x‖ ≤ 1 then x else (starRingEnd ℂ x)⁻¹

/-- The number `e^{2iα}`. -/
noncomputable def zeta (α : ℝ) : ℂ := Complex.exp (2 * (α : ℂ) * Complex.I)

/-- The matrix with entries `φ_r (1 + z ^ p) + u_r + p v_r`, with rows `r` and
with columns indexed by a finite set `P` of exponents. -/
noncomputable def placeMatrix {K R : Type*} [Field K] (z : K) (P : Finset ℕ)
    (φ : R → K → ℝ) (u v : R → ℝ) : Matrix R P ℝ :=
  Matrix.of fun r p => φ r (1 + z ^ (p : ℕ)) + u r + ((p : ℕ) : ℝ) * v r

section NumberField

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The archimedean part of the height: the sum of `log⁺ |σ z|` over the
complex embeddings `σ`. -/
noncomputable def archHeight (z : K) : ℝ :=
  ∑ σ : K →+* ℂ, Real.posLog ‖σ z‖

/-- The nonarchimedean part of the height: the sum of `log⁺ |z|_v` over the
finite places `v`. -/
noncomputable def finHeight (z : K) : ℝ :=
  ∑ᶠ v : FinitePlace K, Real.posLog (v z)

/-- The sum over all places of `log⁺ |z|_v`: the degree of the field times the
logarithmic Weil height of `z`. -/
noncomputable def heightSum (z : K) : ℝ :=
  archHeight z + finHeight z

end NumberField

end EquallySpaced
end AngularRank
