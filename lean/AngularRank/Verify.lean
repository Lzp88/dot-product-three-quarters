import AngularRank.Statements
import AngularRank.MainTheorem
import AngularRank.RationalPoints
import AngularRank.RationalSlopes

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

end AngularRank
