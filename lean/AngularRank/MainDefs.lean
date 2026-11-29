import AngularRank.AssemblyDefs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Statements for the reduction of Theorem 1.1 to the angular rank theorem

Sections 2 and 7 of the paper. Two classical results enter as hypotheses and
are stated here as propositions: the Szemerédi–Trotter theorem and Freiman's
lemma.
-/

namespace AngularRank

open scoped Pointwise

noncomputable section

open Classical in
/-- The set of dot products `p · q` of a finite planar point set, with `p`
and `q` in the set; self-pairs are included. -/
def dotSet (P : Finset (ℝ × ℝ)) : Finset ℝ :=
  (P ×ˢ P).image fun pq => pq.1.1 * pq.2.1 + pq.1.2 * pq.2.2

/-- A line of the plane. -/
def IsLine (l : Set (ℝ × ℝ)) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ l = {x | a * x.1 + b * x.2 = c}

open Classical in
/-- **The Szemerédi–Trotter theorem as a hypothesis**, with its constant `C`:
a finite set `P` of points and a finite set `L` of lines of the plane have at
most `C (|P|^{2/3} |L|^{2/3} + |P| + |L|)` incidences. -/
def SzemerediTrotter (C : ℝ) : Prop :=
  ∀ (P : Finset (ℝ × ℝ)) (L : Finset (Set (ℝ × ℝ))), (∀ l ∈ L, IsLine l) →
    (((P ×ˢ L).filter fun pl => pl.1 ∈ pl.2).card : ℝ) ≤
      C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) + P.card + L.card)

open Classical in
/-- **Freiman's lemma as a hypothesis**: a finite subset `A` of `ℝ^r` that is
not contained in an affine hyperplane satisfies
`|A + A| ≥ (r + 1) |A| - r (r + 1) / 2`. -/
def FreimanLemma : Prop :=
  ∀ (r : ℕ) (A : Finset (Fin r → ℝ)), affineSpan ℝ (A : Set (Fin r → ℝ)) = ⊤ →
    ((r : ℝ) + 1) * A.card - (r : ℝ) * (r + 1) / 2 ≤ ((A + A).card : ℝ)

end

end AngularRank
