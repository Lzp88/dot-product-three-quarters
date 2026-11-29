import AngularRank.Example
import AngularRank.IntegerPoints
import AngularRank.RationalDirections
import AngularRank.Verify

/-!
# Axiom reports

Every theorem below must depend only on `propext`, `Classical.choice` and
`Quot.sound`.
-/

-- The final statements (see `Statements.lean` and `Verify.lean`).
#print axioms AngularRank.verified_angular_rank_theorem
#print axioms AngularRank.verified_distinct_dot_products
#print axioms AngularRank.verified_distinct_dot_products_rational
#print axioms AngularRank.verified_rational_slope_bound
#print axioms AngularRank.verified_rank_height_integer
#print axioms AngularRank.verified_distinct_dot_products_rational_directions
#print axioms AngularRank.verified_distinct_dot_products_integer

-- Section 3.
#print axioms AngularRank.auerbachLemma
#print axioms AngularRank.maximal_inequality
#print axioms AngularRank.spreading
#print axioms AngularRank.two_budgets
#print axioms AngularRank.two_budgets_hypotheses_satisfiable
#print axioms AngularRank.SignedForest.signed_forests
#print axioms AngularRank.SignedForest.projection

-- Section 4.
#print axioms AngularRank.angular_rank_algebraic
#print axioms AngularRank.specializationLemma
#print axioms AngularRank.angular_rank_band
#print axioms AngularRank.angular_rank
#print axioms AngularRank.angular_rank_totally_real
#print axioms AngularRank.angular_rank_rational_slope

-- Section 5.
#print axioms AngularRank.finitePlaceCertificates

-- Section 6.
#print axioms AngularRank.Grid.grid_log_trunc
#print axioms AngularRank.Grid.grid_log_diff
#print axioms AngularRank.Grid.kernel_identities
#print axioms AngularRank.Whitney.forest_and_grid
#print axioms AngularRank.Whitney.forest_and_W
#print axioms AngularRank.Whitney.opposite_mass_root_occupancy
#print axioms AngularRank.exists_infinitePlaceCertificates

-- Sections 2 and 7.
#print axioms AngularRank.Reduction.directional_incidence_bound
#print axioms AngularRank.Reduction.weak_freiman
#print axioms AngularRank.Reduction.dot_products_pay_for_rank
#print axioms AngularRank.Reduction.prefix_sum
#print axioms AngularRank.distinct_dot_products_of_rank_bound
#print axioms AngularRank.distinct_dot_products_rational
#print axioms AngularRank.angular_rank_theorem
#print axioms AngularRank.distinct_dot_products

-- Section 8: integer directions and integer points.
#print axioms AngularRank.Budgets.zero_defect_budget
#print axioms AngularRank.rank_height_integer
#print axioms AngularRank.distinct_dot_products_integer
#print axioms AngularRank.Reduction.weighted_rank_cost
#print axioms AngularRank.distinct_dot_products_rational_directions
#print axioms AngularRank.distinct_dot_products_integer_log
#print axioms AngularRank.verified_equally_spaced_rank
#print axioms AngularRank.verified_equally_spaced_dot_products
#print axioms AngularRank.equally_spaced_rank
#print axioms AngularRank.equally_spaced_dot_products
#print axioms AngularRank.EquallySpaced.mulRank_of_transcendental
#print axioms AngularRank.EquallySpaced.rank_placeMatrix_le
#print axioms AngularRank.EquallySpaced.exists_card_dyadicPrimes_ge
#print axioms AngularRank.EquallySpaced.large_height_rank
#print axioms AngularRank.EquallySpaced.exists_denominator_polynomial
#print axioms AngularRank.EquallySpaced.sum_log_conjugate_differences_ge
#print axioms AngularRank.EquallySpaced.heightSum_ge_of_not_torsion
#print axioms AngularRank.EquallySpaced.exists_separated_conjugates
#print axioms AngularRank.EquallySpaced.large_sieve
#print axioms AngularRank.EquallySpaced.frobenius_bound
#print axioms AngularRank.EquallySpaced.separated_samples_rank
#print axioms AngularRank.EquallySpaced.small_height_rank
