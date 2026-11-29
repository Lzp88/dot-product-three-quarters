import AngularRank.Statements
import AngularRank.MainTheorem
import AngularRank.RationalPoints
import AngularRank.RationalSlopes
import AngularRank.IntegerPoints
import AngularRank.RationalDirections
import AngularRank.EquallySpaced

/-!
# The proved theorems have the statements of `Statements.lean`
-/

namespace AngularRank

/-- Theorem 1.2, with no hypothesis. -/
theorem verified_angular_rank_theorem : Statements.AngularRankTheorem :=
  angular_rank_theorem

/-- Theorem 1.1, from the Szemerédi–Trotter theorem and Freiman's lemma. -/
theorem verified_distinct_dot_products : Statements.DistinctDotProducts :=
  fun _ hST hFreiman => distinct_dot_products hST hFreiman

/-- Theorem 1.1 for rational points, from the same two results; this proof
does not use Section 6 or Lemma 4.3. -/
theorem verified_distinct_dot_products_rational : Statements.DistinctDotProductsRational :=
  fun _ hST hFreiman => distinct_dot_products_rational hST hFreiman

/-- Remark 4.4, with no hypothesis. -/
theorem verified_rational_slope_bound : Statements.RationalSlopeBound :=
  fun _ x y hn hconf hslope => angular_rank_rational_slope hn x y hconf hslope

/-- Theorem 1.4 (rank and height for integer directions), with no hypothesis. -/
theorem verified_rank_height_integer : Statements.RankHeightInteger :=
  fun _ a b hn hconf => rank_height_integer hn a b hconf

/-- Theorem 1.3 (rational directions), from Freiman's lemma; the
Szemerédi–Trotter theorem is not used. -/
theorem verified_distinct_dot_products_rational_directions :
    Statements.DistinctDotProductsRationalDirections :=
  fun hFreiman => distinct_dot_products_rational_directions hFreiman

/-- Integer points, in the weaker form with two logarithms. -/
theorem verified_distinct_dot_products_integer : Statements.DistinctDotProductsInteger :=
  fun hFreiman => distinct_dot_products_integer hFreiman

/-- Theorem 1.5 (equally spaced directions), from Dobrowolski's theorem. -/
theorem verified_equally_spaced_rank : Statements.EquallySpacedRank :=
  fun hDob => equally_spaced_rank hDob

/-- The consequence of Theorem 1.5 for dot products, from Dobrowolski's theorem
and Freiman's lemma. -/
theorem verified_equally_spaced_dot_products : Statements.EquallySpacedDotProducts := by
  intro hDob hFreiman
  obtain ⟨c, hc, h⟩ := equally_spaced_dot_products hDob hFreiman
  refine ⟨c, hc, fun D k α β A P hD hk hpos hle hcard hApos hP => ?_⟩
  refine h D k α β A P hD hk hpos hle hcard hApos fun i r hr => ?_
  have hmem := hP i r hr
  simpa [Reduction.unitAt] using hmem

end AngularRank
