import AngularRank.MainDefs
import AngularRank.RealDefs

/-!
# The final statements, written with the definitions only

This file imports mathlib and the four definition files of the project
(`Defs`, `AssemblyDefs`, `RealDefs`, `MainDefs`) and nothing else. It restates
the final theorems as propositions, so that their meaning can be read without
looking at any proof file. `AngularRank/Verify.lean` checks that the proved
theorems have exactly these statements.
-/

namespace AngularRank.Statements

open AngularRank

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

/-- Theorem 1.1 for point sets with rational coordinates, from the same two
classical results. -/
def DistinctDotProductsRational : Prop :=
  ∀ C : ℝ, SzemerediTrotter C → FreimanLemma →
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
      (∀ p ∈ P, ∃ a b : ℚ, p = ((a : ℝ), (b : ℝ))) →
      c * (P.card : ℝ) ^ (3 / 4 : ℝ) ≤ ((dotSet P).card : ℝ)

/-- Remark 4.4 of the paper: `n ≤ 420 ρ²` for unit vectors in the band that
are parallel to nonzero integer vectors. -/
def RationalSlopeBound : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ), 2 ≤ n → BandConfiguration (RingHom.id ℝ) x y →
    (∀ i, ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ (b : ℝ) * x i = (a : ℝ) * y i) →
    (n : ℝ) ≤ 420 * (mulRank (cosineSet (RingHom.id ℝ) x y) : ℝ) ^ 2

end AngularRank.Statements
