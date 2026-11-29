import Mathlib.Algebra.Algebra.Rat
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real

/-! # The common denominator in Lemma 4.3 -/

namespace AngularRank.FiniteSpecialization

noncomputable section

open MvPolynomial

abbrev Params (ι : Type) := MvPolynomial ι ℚ
abbrev ParamLocalization {ι : Type} (B : Params ι) := Localization.Away B

/-- Evaluation on the principal open set B ≠ 0 in the proof of Lemma 4.3. -/
def evalAt {ι L : Type} [Field L] [Algebra ℚ L] (B : Params ι) (z : ι → L)
    (hz : aeval z B ≠ 0) : ParamLocalization B →ₐ[ℚ] L :=
  IsLocalization.Away.liftAlgHom B (isUnit_iff_ne_zero.mpr hz)

@[simp] theorem evalAt_poly {ι L : Type} [Field L] [Algebra ℚ L] (B : Params ι) (z : ι → L)
    (hz : aeval z B ≠ 0) (p : Params ι) :
    evalAt B z hz (algebraMap _ _ p) = aeval z p :=
  IsLocalization.Away.lift_eq B (isUnit_iff_ne_zero.mpr hz) _

/-- Algebraic independence makes evaluation on the localized coefficient ring injective. -/
theorem evalAt_injective {ι : Type} {t : ι → ℝ} (ht : AlgebraicIndependent ℚ t)
    (B : Params ι) (hb : aeval t B ≠ 0) : Function.Injective (evalAt B t hb) := by
  apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers B)
  intro p hp
  have hp0 : p = 0 := ht (by simpa using hp : aeval t p = aeval t 0)
  simp [hp0]

/-- For finitely many coefficients in ℚ(t), invert the product of their denominators. -/
theorem common_denominator {ι : Type} (t : ι → ℝ) (S : Finset ℝ)
    (hS : ∀ a ∈ S, a ∈ IntermediateField.adjoin ℚ (Set.range t)) :
    ∃ (B : Params ι) (hb : aeval t B ≠ 0), ∀ a ∈ S, a ∈ Set.range (evalAt B t hb) := by
  classical
  have repr (a : S) : ∃ p q : Params ι, aeval t q ≠ 0 ∧ (a : ℝ) * aeval t q = aeval t p := by
    obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_range_iff ℚ t _).mp (hS a a.property)
    by_cases hq : aeval t q = 0
    · exact ⟨0, 1, by simp, by simp [he, hq]⟩
    · exact ⟨p, q, hq, (eq_div_iff hq).mp he⟩
  choose p q hq he using repr
  let B := ∏ a, q a
  have hb : aeval t B ≠ 0 := by
    dsimp only [B]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun a _ => hq a)
  refine ⟨B, hb, ?_⟩
  intro a ha
  let i : S := ⟨a,ha⟩
  let g := algebraMap (Params ι) (ParamLocalization B)
  have hu : IsUnit (g (q i)) := IsLocalization.Away.isUnit_of_dvd B
    (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
  let b := g (p i) * ↑hu.unit⁻¹
  have hmul : b * g (q i) = g (p i) := by
    dsimp only [b]
    calc _ = g (p i) * (↑hu.unit⁻¹ * ↑hu.unit) := by rw [mul_assoc, hu.unit_spec]
         _ = _ := by simp
  refine ⟨b, mul_right_cancel₀ (hq i) ?_⟩
  rw [show a * aeval t (q i) = _ from he i]
  simpa only [g, map_mul, evalAt_poly] using congrArg (evalAt B t hb) hmul

/-- Evaluation of a rational polynomial is continuous in its real parameters. -/
theorem continuous_params {ι : Type} (p : Params ι) :
    Continuous (fun z : ι → ℝ => aeval z p) := by
  simpa only [eval_map, aeval_def] using (p.map (algebraMap ℚ ℝ)).continuous_eval

/-- A total coefficient map for continuity arguments. On B ≠ 0 it is evaluation at z. -/
def coeffAt {ι : Type} (B : Params ι) (t : ι → ℝ) (hb : aeval t B ≠ 0) (z : ι → ℝ) :
    ParamLocalization B →ₐ[ℚ] ℝ :=
  if hz : aeval z B ≠ 0 then evalAt B z hz else evalAt B t hb

theorem coeffAt_good {ι : Type} (B : Params ι) (t : ι → ℝ) (hb : aeval t B ≠ 0)
    (z : ι → ℝ) (hz : aeval z B ≠ 0) : coeffAt B t hb z = evalAt B z hz := dif_pos hz

/-- Locally each coefficient is a polynomial divided by a power of B. -/
theorem continuousAt_coeff {ι : Type} (B : Params ι) (t : ι → ℝ) (hb : aeval t B ≠ 0)
    (a : ParamLocalization B) : ContinuousAt (fun z => coeffAt B t hb z a) t := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj B a
  have hc := (continuous_params p).continuousAt.div ((continuous_params B).continuousAt.pow n)
    (pow_ne_zero n hb)
  apply hc.congr_of_eventuallyEq
  filter_upwards [(continuous_params B).continuousAt.eventually_ne hb] with z hz
  rw [coeffAt_good B t hb z hz]
  apply (eq_div_iff (pow_ne_zero n hz)).mpr
  simpa only [map_mul, map_pow, evalAt_poly] using congrArg (evalAt B z hz) hp

end
end AngularRank.FiniteSpecialization
