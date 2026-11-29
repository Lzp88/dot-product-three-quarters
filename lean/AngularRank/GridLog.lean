import AngularRank.GridProfile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Lemma 6.1. The common-cell profile represents the logarithm -/

namespace AngularRank.Grid

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section

private def density (r s : ℝ) := F (r / s) / s
private def loss (r s : ℝ) := (1 - F (r / s)) / s

/-- Lemma 6.1, measurability of the integrand in `trunc`. -/
private theorem meas_density (r : ℝ) : Measurable (density r) :=
  (continuous_F.measurable.comp (measurable_const.div measurable_id)).div measurable_id

/-- Lemma 6.1, measurability of the complementary profile divided by scale. -/
private theorem meas_loss (r : ℝ) : Measurable (loss r) :=
  (measurable_const.sub (continuous_F.measurable.comp
    (measurable_const.div measurable_id))).div measurable_id

/-- Lemma 6.1, local integrability from the small-scale cutoff. -/
private theorem density_finite {r S : ℝ} (hr : 0 < r) :
    IntegrableOn (density r) (Ioc 0 S) := by
  apply (integrableOn_const (C := 2 / r) (s := Ioc 0 S) (by simp [Real.volume_Ioc])).mono' (meas_density r).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨hs, _⟩ := hs
  have hpos : 0 ≤ density r s := div_nonneg (F_mem _).1 hs.le
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  by_cases h : 2 * s ≤ r
  · rw [density, F_eq_zero (le_trans (by norm_num : √2 ≤ 2) ((le_div_iff₀ hs).mpr h)), zero_div]
    positivity
  · exact (div_le_div_of_nonneg_right (F_mem _).2 hs.le).trans
      ((div_le_div_iff₀ hs hr).mpr (by linarith))

/-- Lemma 6.1, the deficit from coincidence probability one is nonnegative. -/
private theorem loss_nonneg {r s : ℝ} (hs : 0 ≤ s) : 0 ≤ loss r s :=
  div_nonneg (sub_nonneg.mpr (F_mem _).2) hs

/-- Lemma 6.1, the integrable inverse-square bound from display `F-lower`. -/
private theorem loss_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    loss r s ≤ (2 * r) * s ^ (-2 : ℝ) := by
  rw [Real.rpow_neg hs.le, Real.rpow_two]
  have h := F_lower (div_nonneg hr hs.le)
  calc
    _ ≤ (2 * (r / s)) / s := (div_le_div_iff_of_pos_right hs).mpr (by linarith)
    _ = _ := by ring

/-- Lemma 6.1, integrability of the inverse-square majorant above a positive scale. -/
private theorem majorant_finite (r : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => (2 * r) * s ^ (-2 : ℝ)) (Ioi a) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).const_mul _

/-- Lemma 6.1, absolute convergence of the large-scale deficit integral. -/
private theorem loss_finite {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    IntegrableOn (loss r) (Ioi a) := by
  apply (majorant_finite r ha).mono' (meas_loss r).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := ha.trans hs
  rw [Real.norm_eq_abs, abs_of_nonneg (loss_nonneg hs'.le)]
  exact loss_le hr hs'

private def tail (a : ℝ) := ∫ s in Ioi a, loss 1 s

/-- Display `trunc`, the unit-distance error is between zero and twice the reciprocal cutoff. -/
private theorem tail_bounds {a : ℝ} (ha : 0 < a) : 0 ≤ tail a ∧ tail a ≤ 2 / a := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun s hs => loss_nonneg (ha.trans hs).le
  · have h := setIntegral_mono_on (loss_finite zero_le_one ha) (majorant_finite 1 ha)
      measurableSet_Ioi (fun s hs => loss_le zero_le_one (ha.trans hs))
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha] at h
    norm_num [Real.rpow_neg_one, div_eq_mul_inv] at h ⊢
    exact h

/-- The absolute constant of Lemma 6.1, obtained by splitting the unit-distance integral at 1. -/
def cF : ℝ := (∫ s in (0 : ℝ)..1, density 1 s) - tail 1

/-- Display `trunc` for distance one, splitting the scale integral at one. -/
private theorem trunc_one {a : ℝ} (ha : 1 ≤ a) :
    (∫ s in (0 : ℝ)..a, density 1 s) = log a + cF + tail a := by
  have ha' := zero_lt_one.trans_le ha
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (density_finite (S := 1) zero_lt_one)
  have hl := (loss_finite zero_le_one zero_lt_one).mono_set (Ioc_subset_Ioi_self : Ioc 1 a ⊆ Ioi 1)
  have hli := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr hl
  have h0 : (0 : ℝ) ∉ uIcc 1 a := by simp [uIcc_of_le ha]
  have hinv : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 1 a :=
    (continuousOn_inv₀.mono (fun _ hx h => h0 (h ▸ hx))).intervalIntegrable
  have hfun : density 1 = fun s => s⁻¹ - loss 1 s := by
    funext s
    simp only [density, loss, div_eq_mul_inv]
    ring
  have htail := setIntegral_union (Ioc_disjoint_Ioi (le_refl a)) measurableSet_Ioi hl
    (loss_finite zero_le_one ha')
  rw [Ioc_union_Ioi_eq_Ioi ha] at htail
  rw [← intervalIntegral.integral_add_adjacent_intervals hi
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr
      ((density_finite (S := a) zero_lt_one).mono_set (Ioc_subset_Ioc_left zero_le_one)))]
  rw [show (∫ s in (1 : ℝ)..a, density 1 s) = _ by
    rw [hfun, intervalIntegral.integral_sub hinv hli, integral_inv h0, div_one,
      intervalIntegral.integral_of_le ha]]
  unfold cF tail
  linarith

/-- Display `trunc`, reducing an arbitrary distance to one by a change of scale. -/
private theorem rescale {r : ℝ} (hr : 0 < r) (S : ℝ) :
    (∫ s in (0 : ℝ)..S, density r s) = ∫ t in (0 : ℝ)..S / r, density 1 t := by
  have h (s : ℝ) : density r s = density 1 (s / r) / r := by
    simp [density, hr.ne', div_eq_mul_inv, mul_comm, mul_assoc]
  simp_rw [h, intervalIntegral.integral_div, intervalIntegral.integral_comp_div _ hr.ne']
  simp [hr.ne']

/-- Lemma 6.1, display `trunc`, with its signed, uniform truncation error. -/
theorem grid_log_trunc {r S : ℝ} (hr : 0 < r) (hS : r ≤ S) :
    ∃ η : ℝ, 0 ≤ η ∧ η ≤ 2 * r / S ∧
      (∫ s in (0 : ℝ)..S, F (r / s) / s) = log S - log r + cF + η := by
  have ha : 1 ≤ S / r := (one_le_div hr).mpr hS
  have hb := tail_bounds (zero_lt_one.trans_le ha)
  refine ⟨tail (S / r), hb.1, ?_, ?_⟩
  · simpa [div_div_eq_mul_div] using hb.2
  · rw [← Real.log_div (hr.trans_le hS).ne' hr.ne']
    exact (rescale hr S).trans (trunc_one ha)

/-- The centered truncated count from Lemma 6.1 tends to the finite part of its logarithm. -/
theorem trunc_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun S => (∫ s in (0 : ℝ)..S, F (r / s) / s) - log S) atTop (𝓝 (cF - log r)) := by
  change Tendsto (fun S => (∫ s in (0 : ℝ)..S, density r s) - log S) _ _
  have h : Tendsto (fun S => tail (S / r)) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun S => (2 * r) / S)
    · filter_upwards [eventually_ge_atTop r] with S hS
      exact (tail_bounds (div_pos (hr.trans_le hS) hr)).1
    · filter_upwards [eventually_ge_atTop r] with S hS
      simpa [div_div_eq_mul_div] using (tail_bounds (div_pos (hr.trans_le hS) hr)).2
    · exact tendsto_const_nhds.div_atTop tendsto_id
  have h' := (tendsto_const_nhds (x := cF - log r) (f := atTop)).add h
  rw [add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop r] with S hS
  rw [rescale hr, trunc_one ((one_le_div hr).mpr hS), Real.log_div (hr.trans_le hS).ne' hr.ne']
  ring

/-- Lemma 6.1, display `diff`, including absolute convergence with respect to `ds/s`. -/
theorem grid_log_diff {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    IntegrableOn (fun s => (F (r / s) - F (r' / s)) / s) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), (F (r / s) - F (r' / s)) / s) = log (r' / r) := by
  let f := fun s => (F (r / s) - F (r' / s)) / s
  have hd : f = fun s => density r s - density r' s := by funext s; exact sub_div ..
  have hl : f = fun s => loss r' s - loss r s := by
    funext s
    dsimp [f, loss]
    ring
  have hf : IntegrableOn f (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    exact ⟨hd ▸ (density_finite hr).sub (density_finite hr'),
      hl ▸ (loss_finite hr'.le zero_lt_one).sub (loss_finite hr.le zero_lt_one)⟩
  refine ⟨hf, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id) ?_⟩
  have h := (trunc_limit hr).sub (trunc_limit hr')
  rw [Real.log_div hr'.ne' hr.ne', show log r' - log r = (cF - log r) - (cF - log r') by ring]
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hS
  change _ = ∫ s in (0 : ℝ)..S, f s
  change ((∫ s in (0 : ℝ)..S, density r s) - log S) - ((∫ s in (0 : ℝ)..S, density r' s) - log S) = _
  rw [hd, intervalIntegral.integral_sub
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mpr (density_finite hr))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hS).mpr (density_finite hr'))]
  ring

/-- Finite-scale absolute integrability of the common-cell count in Lemma 6.1. -/
theorem integrable_truncated {r : ℝ} (hr : 0 < r) (S : ℝ) :
    IntegrableOn (fun s => F (r / s) / s) (Ioc 0 S) := density_finite hr

/-- The finiteness argument following display `Qdef`. A common-cell bound controls small
scales, and a separated-pair bound controls large scales. -/
theorem integrable_occupied_weight {w : ℝ → ℝ} (hw : Measurable w)
    {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hn : ∀ s > 0, 0 ≤ w s)
    (hc : ∀ s > 0, w s ≤ F (r / s)) (hs : ∀ s > 0, w s ≤ 1 - F (d / s)) :
    IntegrableOn (fun s => w s / s) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · apply (density_finite hr).mono' (hw.div measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
    simp only [Pi.div_apply, id_eq]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hn s h.1) h.1.le)]
    exact div_le_div_of_nonneg_right (hc s h.1) h.1.le
  · apply (loss_finite hd zero_lt_one).mono' (hw.div measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s h
    have h' : 0 < s := zero_lt_one.trans h
    simp only [Pi.div_apply, id_eq]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hn s h') h'.le)]
    exact div_le_div_of_nonneg_right (hs s h') h'.le

end
end AngularRank.Grid
