import AngularRank.AssemblyDefs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Statements for arbitrary real directions

Section 4.4 of the paper: the angular rank theorem for arbitrary real unit
vectors is deduced from the case of algebraic coordinates by the finite exact
specialization lemma (Lemma 4.3), which enters as a hypothesis.
-/

namespace AngularRank

noncomputable section

/-- **Lemma 4.3 (finite exact specialization) as a hypothesis.** For a real
point `x` and finitely many polynomials `H_k` with rational coefficients,
every neighborhood of `x` contains a point `y` with real algebraic coordinates
such that `H_k(y)` and `H_k(x)` are both zero, both positive, or both
negative, for each `k`. -/
def SpecializationLemma : Prop :=
  ∀ (m s : ℕ) (x : Fin m → ℝ) (H : Fin s → MvPolynomial (Fin m) ℚ),
    ∀ U ∈ nhds x, ∃ y ∈ U, (∀ i, IsAlgebraic ℚ (y i)) ∧
      ∀ k,
        (MvPolynomial.aeval x (H k) = (0 : ℝ) → MvPolynomial.aeval y (H k) = (0 : ℝ)) ∧
        ((0 : ℝ) < MvPolynomial.aeval x (H k) → (0 : ℝ) < MvPolynomial.aeval y (H k)) ∧
        (MvPolynomial.aeval x (H k) < (0 : ℝ) → MvPolynomial.aeval y (H k) < (0 : ℝ))

/-- The set of cosines `cos (θ_i - θ_j)`, `i ≠ j`, of the unit vectors
`u_i = (cos θ_i, sin θ_i)`. -/
def angleCosineSet {n : ℕ} (θ : Fin n → ℝ) : Set ℝ :=
  {t | ∃ i j, i ≠ j ∧ t = Real.cos (θ i - θ j)}

end

end AngularRank
