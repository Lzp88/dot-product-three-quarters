import AngularRank.RealDefs
import AngularRank.SpecializationField
import AngularRank.SpecializationFiber

/-!
# Lemma 4.3: finite exact specialization

Section 4.4 of the paper.
-/

namespace AngularRank

open FiniteSpecialization Filter
open scoped Topology

/-- **Lemma 4.3 (finite exact specialization).** For a real point `x` and
finitely many polynomials `H_k` with rational coefficients, every
neighborhood of `x` contains a point `y` with real algebraic coordinates such
that `H_k(y)` and `H_k(x)` are both zero, both positive, or both negative,
for each `k`. -/
theorem specializationLemma : SpecializationLemma := by
  classical
  intro m s x H U hU
  by_cases hAlg : ∀ i, IsAlgebraic ℚ (x i)
  · exact ⟨x, mem_of_mem_nhds hU, hAlg, fun _ => ⟨id, id, id⟩⟩
  obtain ⟨ι, _, t, B, hb, ⟨D⟩⟩ := exists_local_model x H
  let Y (z : (ι → ℝ) × ℝ) (i : Fin m) := value hb (D.R i) z.1 z.2
  have hbase : Y (t,D.α) = x := by
    funext i
    exact (value_at_base hb (D.R i) D.α).trans (D.coord i)
  have hY : ContinuousAt Y (t,D.α) :=
    continuousAt_pi.mpr (fun i => continuousAt_value hb (D.R i) D.α)
  let V := {y | y ∈ U ∧ ∀ k,
    (0 < MvPolynomial.aeval x (H k) → 0 < MvPolynomial.aeval y (H k)) ∧
    (MvPolynomial.aeval x (H k) < 0 → MvPolynomial.aeval y (H k) < 0)}
  have hV : V ∈ 𝓝 x := by
    apply Filter.Eventually.and hU
    apply Filter.eventually_all.mpr
    intro k
    have hc := (continuous_params (H k)).continuousAt (x := x)
    apply Filter.Eventually.and
    · by_cases h : 0 < MvPolynomial.aeval x (H k)
      · exact (continuousAt_const.eventually_lt hc h).mono (fun y hy _ => hy)
      · exact Filter.Eventually.of_forall (fun _ hp => (h hp).elim)
    · by_cases h : MvPolynomial.aeval x (H k) < 0
      · exact (hc.eventually_lt continuousAt_const h).mono (fun y hy _ => hy)
      · exact Filter.Eventually.of_forall (fun _ hp => (h hp).elim)
  have hW : Y ⁻¹' V ∈ 𝓝 (t,D.α) := hY (hbase.symm ▸ hV)
  obtain ⟨q, β, hnear, hq, hroot⟩ := nearby_root hb D.P D.α D.root D.sep hW
  obtain ⟨hy, hz⟩ := fiber_solution D q β hq hroot
  exact ⟨_, hnear.1, hy, fun k => ⟨hz k, hnear.2 k⟩⟩

end AngularRank
