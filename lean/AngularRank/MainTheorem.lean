import AngularRank.MainDefs
import AngularRank.RealDefs
import AngularRank.Real
import AngularRank.Auerbach
import AngularRank.FinitePlaces
import AngularRank.InfinitePlaces
import AngularRank.SpecializationProof
import AngularRank.Reduction

/-!
# The two theorems of the introduction

Theorem 1.2 (the angular rank theorem) without hypotheses, and Theorem 1.1
(distinct dot products) assuming the Szemerédi–Trotter theorem and Freiman's
lemma.
-/

namespace AngularRank

noncomputable section

/-- **Theorem 1.2 (angular rank theorem).** There is an absolute constant `K`
such that, for `n ≥ 2` distinct unit vectors `u_i = (cos θ_i, sin θ_i)` whose
angles lie in an interval of width `π/6`, one has `n ≤ K ρ²`, where `ρ` is the
multiplicative rank of the cosines `u_i · u_j = cos (θ_i - θ_j)`, `i ≠ j`. -/
theorem angular_rank_theorem :
    ∃ K : ℝ, ∀ (n : ℕ) (θ : Fin n → ℝ) (a : ℝ), 2 ≤ n → Function.Injective θ →
      (∀ i, a ≤ θ i ∧ θ i ≤ a + Real.pi / 6) →
      (n : ℝ) ≤ K * (mulRank (angleCosineSet θ) : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_infinitePlaceCertificates
  exact ⟨28 * max (5 / 2) C * max 6 C, fun n θ a hn hinj harc =>
    angular_rank auerbachLemma finitePlaceCertificates hC specializationLemma hn θ a hinj harc⟩

/-- **Theorem 1.1.** Assume the Szemerédi–Trotter theorem and Freiman's
lemma. There is `c > 0` such that every finite set `P` of at least two points
of the plane has at least `c |P|^{3/4}` dot products. -/
theorem distinct_dot_products {C : ℝ}
    (hST : SzemerediTrotter C) (hFreiman : FreimanLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
      c * (P.card : ℝ) ^ (3 / 4 : ℝ) ≤ ((dotSet P).card : ℝ) := by
  obtain ⟨C', hC'⟩ := exists_infinitePlaceCertificates
  obtain ⟨c, hc, bound⟩ := distinct_dot_products_of_rank_bound
    (K := 28 * max (5 / 2) C' * max 6 C') hST hFreiman (fun _ => True)
    (fun _ _ _ _ => trivial)
    (fun n x y hn hband _ => angular_rank_band auerbachLemma finitePlaceCertificates hC'
      specializationLemma hn x y hband)
  exact ⟨c, hc, fun P hP => bound P hP (fun _ _ _ => trivial)⟩

end

end AngularRank
