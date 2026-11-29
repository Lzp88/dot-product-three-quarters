import AngularRank.MainDefs
import AngularRank.RealDefs
import AngularRank.IntegerDefs

/-!
# The final statements, written with the definitions only

This file imports mathlib and the five definition files of the project
(`Defs`, `AssemblyDefs`, `RealDefs`, `MainDefs`, `IntegerDefs`) and nothing
else. It restates the final theorems as propositions, so that their meaning
can be read without looking at any proof file. `AngularRank/Verify.lean` checks that the proved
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

/-- Theorem 1.3 of the paper (rational directions), from Freiman's lemma:
every point is a nonnegative multiple of an integer vector with coordinates
at most `B` in absolute value. -/
def DistinctDotProductsRationalDirections : Prop :=
  FreimanLemma →
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (ℝ × ℝ)) (B : ℝ), 2 ≤ P.card → 1 ≤ B →
      (∀ p ∈ P, ∃ (a b : ℤ) (s : ℝ), 0 ≤ s ∧ p = (s * (a : ℝ), s * (b : ℝ)) ∧
        |(a : ℝ)| ≤ B ∧ |(b : ℝ)| ≤ B) →
      c * (P.card : ℝ) ≤ ((dotSet P).card : ℝ) * Real.log (2 * B)

/-- Integer points, in the weaker form with the additional factor
`log (2 |P|)`, from Freiman's lemma. It is a consequence of
`DistinctDotProductsRationalDirections`; it was proved first and is kept. -/
def DistinctDotProductsInteger : Prop :=
  FreimanLemma →
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (ℝ × ℝ)) (X : ℝ), 2 ≤ P.card → 1 ≤ X →
      (∀ p ∈ P, ∃ a b : ℤ, p = ((a : ℝ), (b : ℝ)) ∧ |(a : ℝ)| ≤ X ∧ |(b : ℝ)| ≤ X) →
      c * (P.card : ℝ) ≤
        ((dotSet P).card : ℝ) * Real.log (2 * X) * Real.log (2 * (P.card : ℝ))

end AngularRank.Statements
