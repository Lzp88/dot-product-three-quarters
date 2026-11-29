import AngularRank.GridNested
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The logarithmic phase average of Section 6.1 -/

namespace AngularRank.Grid

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section

/-- Display `phase`, positivity of the length of the phase interval. -/
private theorem log_two_pos : 0 < log 2 := Real.log_pos (by norm_num)

private def strip (k : ℤ) := Ioc (k • log 2) ((k + 1) • log 2)

/-- Display `phase`, the integer translates of one logarithmic period cover the line. -/
private theorem strips_cover : ⋃ k, strip k = univ := iUnion_Ioc_zsmul log_two_pos

/-- Display `phase`, the scale in logarithmic coordinates is `τ + k log 2`. -/
private theorem side_exp (τ : ℝ) (k : ℤ) : side τ k = exp (τ + k • log 2) := by
  rw [side, Real.exp_add, zsmul_eq_mul, ← Real.rpow_intCast,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (log 2)]

/-- Display `phase`, summing translates over one period recovers the integral on the line. -/
private theorem integral_strips (g : ℝ → ℝ) (hg : Integrable g) :
    (∫ τ in Ioc 0 (log 2), ∑' k : ℤ, g (τ + k • log 2)) = ∫ x, g x := by
  have shift_eq (f : ℝ → ℝ) (k : ℤ) :
      (∫ τ in Ioc 0 (log 2), f (τ + k • log 2)) = ∫ x in strip k, f x := by
    rw [← intervalIntegral.integral_of_le log_two_pos.le, intervalIntegral.integral_comp_add_right,
      zero_add, strip, add_zsmul, one_zsmul, add_comm (log 2)]
    exact intervalIntegral.integral_of_le (by linarith [log_two_pos])
  have tile (f : ℝ → ℝ) (hf : Integrable f) :
      HasSum (fun k : ℤ => ∫ τ in Ioc 0 (log 2), f (τ + k • log 2)) (∫ x, f x) := by
    simp_rw [shift_eq]
    have h := hasSum_integral_iUnion (μ := (volume : Measure ℝ)) (s := strip) (f := f) (fun k : ℤ => measurableSet_Ioc
      (a := k • log 2) (b := (k + 1) • log 2)) (pairwise_disjoint_Ioc_zsmul _)
      (by rw [strips_cover]; exact hf.integrableOn)
    rwa [strips_cover, Measure.restrict_univ] at h
  rw [← integral_tsum_of_summable_integral_norm (fun k : ℤ => (hg.comp_add_right (k • log 2)).integrableOn)
    (tile _ hg.norm).summable]
  exact (tile _ hg).tsum_eq

/-- Display `phase` in Section 6.1, for an absolutely integrable scale statistic.
The integral over the phase is `log 2` times its normalized expectation. -/
theorem phase_integral (f : ℝ → ℝ) (hf : IntegrableOn (fun s => f s / s) (Ioi 0)) :
    (∫ τ in Ioc 0 (log 2), ∑' k : ℤ, f (side τ k)) = ∫ s in Ioi (0 : ℝ), f s / s := by
  have h (x : ℝ) : |exp x| • (f (exp x) / exp x) = f (exp x) := by
    rw [abs_of_pos (exp_pos x), smul_eq_mul]; field_simp
  have H := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn (fun s => f s / s)
  simp only [image_univ, range_exp, h, integrableOn_univ] at H
  have ht := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn (fun s => f s / s)
  simp only [image_univ, range_exp, h, Measure.restrict_univ] at ht
  simp_rw [side_exp]
  exact (integral_strips (fun x => f (exp x)) (H.mp hf)).trans ht.symm

/-- Display `phase` in Section 6.1, for a nonnegative measurable statistic, allowing infinity. -/
theorem phase_lintegral (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ τ in Ioc 0 (log 2), ∑' k : ℤ, f (side τ k)) =
      ∫⁻ s in Ioi (0 : ℝ), f s / ENNReal.ofReal s := by
  have h (x : ℝ) : ENNReal.ofReal |exp x| * (f (exp x) / ENNReal.ofReal (exp x)) = f (exp x) := by
    rw [abs_of_pos (exp_pos x), mul_comm, ENNReal.div_mul_cancel (by positivity) ENNReal.ofReal_ne_top]
  have ht := lintegral_image_eq_lintegral_abs_deriv_mul (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn (fun s => f s / ENNReal.ofReal s)
  simp only [image_univ, range_exp, h, Measure.restrict_univ] at ht
  rw [ht]
  simp_rw [side_exp]
  rw [lintegral_tsum (f := fun (k : ℤ) (τ : ℝ) => f (exp (τ + k • log 2))) (fun k : ℤ => (hf.comp (continuous_exp.measurable.comp
    (measurable_id.add_const (k • log 2)))).aemeasurable)]
  have H := lintegral_iUnion (μ := (volume : Measure ℝ)) (s := strip) (fun k : ℤ => measurableSet_Ioc
    (a := k • log 2) (b := (k + 1) • log 2)) (pairwise_disjoint_Ioc_zsmul _) (fun x => f (exp x))
  rw [strips_cover, Measure.restrict_univ] at H
  rw [H]
  apply tsum_congr
  intro k
  have he : (fun x : ℝ => x + k • log 2) ⁻¹' strip k = Ioc 0 (log 2) := by
    ext x
    simp [strip, add_mul]
  rw [← he]
  exact (measurePreserving_add_right volume (k • log 2)).setLIntegral_comp_preimage
    measurableSet_Ioc (hf.comp continuous_exp.measurable)

end
end AngularRank.Grid
