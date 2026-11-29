import AngularRank.AssemblyDefs
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Statements for equally spaced directions

The theorem on equally spaced directions bounds from below the multiplicative
rank of the cosines `cos (k α)`, `1 ≤ k < D`, of the differences of `D`
equally spaced angles. Its proof uses Dobrowolski's lower bound for the Mahler
measure of a nonzero algebraic integer which is not a root of unity. That
theorem is not in mathlib; it enters as a hypothesis and is stated here as a
proposition.
-/

namespace AngularRank

open Polynomial

/-- **Dobrowolski's theorem**, in a weak form. There is an absolute `b > 0`
such that every monic irreducible `f ∈ ℤ[X]` other than `X` which divides no
`X ^ n - 1` with `n ≥ 1` has logarithmic Mahler measure at least
`b / log³ (2 deg f)`. In other words, a nonzero algebraic integer of degree `d`
which is not a root of unity has Mahler measure at least `exp (b / log³ (2d))`. -/
def DobrowolskiBound : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → f ≠ X →
    (∀ n : ℕ, 0 < n → ¬ f ∣ X ^ n - 1) →
    b / Real.log (2 * (f.natDegree : ℝ)) ^ 3 ≤
      (f.map (Int.castRingHom ℂ)).logMahlerMeasure

/-- The cosines `cos (k α)`, `1 ≤ k < D`, of the nonzero differences of the
`D` equally spaced angles `0, α, …, (D - 1) α`. -/
def equallySpacedCosines (D : ℕ) (α : ℝ) : Set ℝ :=
  (fun k : ℕ => Real.cos ((k : ℝ) * α)) '' Set.Ico 1 D

end AngularRank
