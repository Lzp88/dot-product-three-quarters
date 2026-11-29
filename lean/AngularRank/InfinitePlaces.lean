import AngularRank.AssemblyDefs
import AngularRank.WhitneyCertificate

/-!
# Theorem 4.2: the certificates at the infinite places

Section 6 of the paper.
-/

namespace AngularRank

/-- **Theorem 4.2 (infinite places).** There is an absolute constant `C` such
that, for all nonzero complex numbers `z_1, …, z_n` (`n ≥ 2`) with the `2n`
numbers `±z_i` distinct, there is a correction matrix with off-diagonal
entries `log |(z_i + z_j)/(z_i - z_j)|` such that `(Q, 1)` is a certificate
for the matrix `W` of the theorem with constants `(1/2, C, C)`. -/
theorem exists_infinitePlaceCertificates : ∃ C : ℝ, InfinitePlaceCertificates C := by
  exact ⟨Whitney.certificateConstant, Whitney.certificate_at_infinity⟩

end AngularRank
