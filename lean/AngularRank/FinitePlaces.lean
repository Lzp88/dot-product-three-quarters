import AngularRank.AssemblyDefs
import AngularRank.FiniteConstruction

/-!
# Theorem 4.1: the certificates at the finite places

Section 5 of the paper.
-/

namespace AngularRank

/-- **Theorem 4.1 (finite places).** For a band configuration over a number
field, every finite place has a certificate with defect zero and constants
`(1/2, 5/2, 6)` whose off-diagonal entries are at most
`log |c_ij|_v - log |Δ_ij|_v`, and all but finitely many places have zero
matrix and zero correction. -/
theorem finitePlaceCertificates : FinitePlaceCertificates := by
  classical
  intro L _ _ n σ x y hn h
  choose Q cert bound zero using FiniteLocal.at_place hn h
  obtain ⟨S,hs,good⟩ := FiniteLocal.good_places h
  refine ⟨Q,cert,bound,hs.subset ?_⟩
  intro v hv
  by_contra hS
  have hw : finiteW x y v = 0 := by
    ext i j
    by_cases e : i = j
    · simp [finiteW,e]
    · simp [finiteW,e,(good v hS).2 i j e]
  exact hv.elim (fun h => h hw) (fun h => h (zero v hw))

end AngularRank
