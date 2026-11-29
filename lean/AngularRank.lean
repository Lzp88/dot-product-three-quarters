import AngularRank.Assembly
import AngularRank.AssemblyDefs
import AngularRank.AssemblyProof
import AngularRank.Auerbach
import AngularRank.Basic
import AngularRank.Budgets
import AngularRank.CertificateMono
import AngularRank.Check
import AngularRank.CosineRelations
import AngularRank.Defs
import AngularRank.DirectionalIncidence
import AngularRank.Example
import AngularRank.FiniteConstruction
import AngularRank.FinitePlaces
import AngularRank.FiniteScaling
import AngularRank.Forest
import AngularRank.GridKernel
import AngularRank.GridLog
import AngularRank.GridNested
import AngularRank.GridOccupied
import AngularRank.GridPhase
import AngularRank.GridPlane
import AngularRank.GridProfile
import AngularRank.GridShift
import AngularRank.InfinitePlaces
import AngularRank.LocalCertificate
import AngularRank.LocalHistory
import AngularRank.LocalLevels
import AngularRank.LocalProjective
import AngularRank.LocalTower
import AngularRank.LocalTreeMetric
import AngularRank.LocalValuation
import AngularRank.MainDefs
import AngularRank.MainTheorem
import AngularRank.Matching
import AngularRank.Maximal
import AngularRank.Places
import AngularRank.PrefixSum
import AngularRank.RankBound
import AngularRank.RankCost
import AngularRank.RationalCoordinates
import AngularRank.RationalPoints
import AngularRank.RationalSlopes
import AngularRank.Rays
import AngularRank.Real
import AngularRank.RealDefs
import AngularRank.Reduction
import AngularRank.Specialization
import AngularRank.SpecializationDenominators
import AngularRank.SpecializationFiber
import AngularRank.SpecializationField
import AngularRank.SpecializationModel
import AngularRank.SpecializationProof
import AngularRank.SpecializationRoot
import AngularRank.Spreading
import AngularRank.Statements
import AngularRank.TotallyRealPlaces
import AngularRank.TwoBudgets
import AngularRank.Verify
import AngularRank.WeakFreiman
import AngularRank.WhitneyAnnuli
import AngularRank.WhitneyAverage
import AngularRank.WhitneyCertificate
import AngularRank.WhitneyComparison
import AngularRank.WhitneyDepth
import AngularRank.WhitneyDepthMean
import AngularRank.WhitneyForest
import AngularRank.WhitneyGeometry
import AngularRank.WhitneyGrid
import AngularRank.WhitneyIncidence
import AngularRank.WhitneyMeasurable
import AngularRank.WhitneyOccupancy
import AngularRank.WhitneyPacking
import AngularRank.WhitneyProjection
import AngularRank.WhitneyStatistics

/-!
# Distinct dot products and the multiplicative rank of directions

Lean 4 formalization of the paper. The final statements are in
`AngularRank/Statements.lean`; `AngularRank/Verify.lean` proves them, and
`AngularRank/Check.lean` prints the axioms they depend on.
-/
