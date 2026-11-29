import AngularRank.MainDefs

/-!
# Definitions for integer directions and integer points

The unit vector in the direction of a nonzero integer vector.
-/

namespace AngularRank

noncomputable section

/-- The first coordinate of the unit vector in the direction of the integer
vector `(a, b)`. -/
def dirX (a b : ℤ) : ℝ :=
  (a : ℝ) / Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)

/-- The second coordinate of the unit vector in the direction of the integer
vector `(a, b)`. -/
def dirY (a b : ℤ) : ℝ :=
  (b : ℝ) / Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)

end

end AngularRank
