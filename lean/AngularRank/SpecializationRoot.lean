import AngularRank.SpecializationDenominators
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! # The sign change and rational specialization of a simple root in Lemma 4.3 -/

namespace AngularRank.FiniteSpecialization

noncomputable section

open Polynomial Filter Set
open scoped Topology

/-- Evaluate the parameters of a localized polynomial and then its last variable. -/
def value {ι : Type} {B : Params ι} {t : ι → ℝ} (hb : MvPolynomial.aeval t B ≠ 0)
    (p : Polynomial (ParamLocalization B)) (z : ι → ℝ) (v : ℝ) : ℝ :=
  (p.map (coeffAt B t hb z).toRingHom).eval v

theorem value_at_base {ι : Type} {B : Params ι} {t : ι → ℝ} (hb : MvPolynomial.aeval t B ≠ 0)
    (p : Polynomial (ParamLocalization B)) (v : ℝ) :
    value hb p t v = (p.map (evalAt B t hb).toRingHom).eval v := by
  rw [value, coeffAt_good _ _ _ _ hb]

/-- The expressions Rᵢ(T,X) and P(T,X) are continuous near (t,v). -/
theorem continuousAt_value {ι : Type} {B : Params ι} {t : ι → ℝ} (hb : MvPolynomial.aeval t B ≠ 0)
    (p : Polynomial (ParamLocalization B)) (v : ℝ) :
    ContinuousAt (fun z : (ι → ℝ) × ℝ => value hb p z.1 z.2) (t,v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [value, Polynomial.map_add, Polynomial.eval_add, Pi.add_def] using hp.add hq
  | monomial n a =>
    simp only [value, Polynomial.map_monomial, Polynomial.eval_monomial]
    change ContinuousAt (fun z : (ι → ℝ) × ℝ => coeffAt B t hb z.1 a * z.2 ^ n) (t,v)
    exact ((continuousAt_coeff B t hb a).comp (x := (t,v)) continuous_fst.continuousAt).mul
      (continuous_snd.continuousAt.pow n)

/-- At a simple real root, the two endpoint values have opposite signs in every
sufficiently small symmetric interval. The interval can be kept inside any given neighborhood. -/
private theorem sign_bracket (p : Polynomial ℝ) {α : ℝ} (hroot : p.eval α = 0)
    (hsimple : p.derivative.eval α ≠ 0) {V : Set ℝ} (hV : V ∈ 𝓝 α) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε < δ →
      Icc (α-ε) (α+ε) ⊆ V ∧ p.eval (α-ε) * p.eval (α+ε) < 0 := by
  obtain ⟨q, hp⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hq : q.eval α ≠ 0 := by
    simpa [hp, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C] using hsimple
  have hsign : ∀ᶠ y in 𝓝 α, 0 < q.eval y * q.eval α :=
    continuousAt_const.eventually_lt (q.continuous.continuousAt.mul continuousAt_const)
      (show 0 < q.eval α * q.eval α from mul_self_pos.mpr hq)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hsign)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεδ
  have hsub : Icc (α-ε) (α+ε) ⊆ V ∩ {y | 0 < q.eval y * q.eval α} := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hle : α-ε ≤ α+ε := by linarith
  have hl : 0 < q.eval (α-ε) * q.eval α := (hsub (left_mem_Icc.mpr hle)).2
  have hr : 0 < q.eval (α+ε) * q.eval α := (hsub (right_mem_Icc.mpr hle)).2
  have hprod : 0 < q.eval (α-ε) * q.eval (α+ε) := by
    rcases mul_pos_iff.mp hl with hl | hl <;> rcases mul_pos_iff.mp hr with hr | hr
    · exact mul_pos hl.1 hr.1
    · linarith [hl.2, hr.2]
    · linarith [hl.2, hr.2]
    · exact mul_pos_of_neg_of_neg hl.1 hr.1
  refine ⟨fun y hy => (hsub hy).1, ?_⟩
  rw [hp]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have he : 0 < ε^2 * (q.eval (α-ε) * q.eval (α+ε)) := mul_pos (sq_pos_of_pos hε) hprod
  linarith only [he]

/-- The rational parameters can be chosen so that P(q,X) has a root β and
(q,β) lies in any prescribed neighborhood of (t,α). -/
theorem nearby_root {ι : Type} {B : Params ι} {t : ι → ℝ} (hb : MvPolynomial.aeval t B ≠ 0)
    (p : Polynomial (ParamLocalization B)) (α : ℝ)
    (hroot : (p.map (evalAt B t hb).toRingHom).eval α = 0)
    (hsep : (p.map (evalAt B t hb).toRingHom).Separable)
    {W : Set ((ι → ℝ) × ℝ)} (hW : W ∈ 𝓝 (t,α)) :
    ∃ (q : ι → ℚ) (β : ℝ), ((fun i => (q i : ℝ)), β) ∈ W ∧
      MvPolynomial.aeval (fun i => (q i : ℝ)) B ≠ 0 ∧ value hb p (fun i => (q i : ℝ)) β = 0 := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hW
  let p₀ := p.map (evalAt B t hb).toRingHom
  have hd : p₀.derivative.eval α ≠ 0 := hsep.eval₂_derivative_ne_zero (f := RingHom.id ℝ)
    (by simpa using hroot)
  obtain ⟨δ, hδ, hbracket⟩ := sign_bracket p₀ hroot hd hV
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  obtain ⟨hI, hs⟩ := hbracket ε hε (half_lt_self hδ)
  have hc (v : ℝ) : ContinuousAt (fun z => value hb p z v) t :=
    (continuousAt_value hb p v).comp (f := fun z : ι → ℝ => (z,v))
      (continuousAt_id.prodMk continuousAt_const)
  have hop : ∀ᶠ z in 𝓝 t, value hb p z (α-ε) * value hb p z (α+ε) < 0 :=
    ((hc _).mul (hc _)).eventually_lt continuousAt_const (by
      simpa only [Pi.mul_apply, value_at_base] using hs)
  have hgood : ∀ᶠ z in 𝓝 t, z ∈ U ∧ MvPolynomial.aeval z B ≠ 0 ∧
      value hb p z (α-ε) * value hb p z (α+ε) < 0 :=
    Filter.Eventually.and hU (((continuous_params B).continuousAt.eventually_ne hb).and hop)
  have hdense : DenseRange (fun (q : ι → ℚ) i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q,hqU,hqB,hq⟩ := hdense.mem_nhds hgood
  let z (i : ι) : ℝ := q i
  let f := value hb p z
  have hcont : Continuous f := (p.map (coeffAt B t hb z).toRingHom).continuous
  have hle : α-ε ≤ α+ε := by linarith
  have hz : 0 ∈ f '' Icc (α-ε) (α+ε) := by
    change f (α-ε) * f (α+ε) < 0 at hq
    rcases mul_neg_iff.mp hq with h | h
    · exact intermediate_value_Icc' hle hcont.continuousOn ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc hle hcont.continuousOn ⟨h.1.le,h.2.le⟩
  obtain ⟨β,hβ,he⟩ := hz
  exact ⟨q,β,hUV ⟨hqU,hI hβ⟩,hqB,he⟩

end
end AngularRank.FiniteSpecialization
