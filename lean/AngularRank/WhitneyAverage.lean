import AngularRank.WhitneyMeasurable
import AngularRank.WhitneyForest
import AngularRank.GridKernel

/-! # Averaging formulas for the Whitney estimates in Sections 6.3 and 6.4 -/

namespace AngularRank.Whitney
open Grid Real Set MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section

/-- Unnormalized logarithmic phase times the joint law of the rotation and nested shifts. -/
def raw : Measure Sample := (volume.restrict (Ioc 0 w)).prod gridLaw

instance : IsFiniteMeasure raw := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 w)) := ⟨by simp [Real.volume_Ioc]⟩
  exact (inferInstance : IsFiniteMeasure ((volume.restrict (Ioc 0 w)).prod gridLaw))

/-- The unnormalized averaging measure in Sections 6.3–6.5 has mass log two. -/
theorem raw_univ : raw.real univ = w := by
  rw [measureReal_def, raw, ← univ_prod_univ, Measure.prod_prod]
  simp [Real.volume_Ioc, w_pos.le]

/-- The phase lies in its prescribed interval almost everywhere for the averages of Section 6.3. -/
theorem valid_ae : ∀ᵐ g ∂raw, Valid g := by
  have h : ∀ᵐ τ : ℝ ∂volume.restrict (Ioc 0 w), τ ∈ Icc 0 w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using ⟨ht.1.le,ht.2⟩
  exact (Measure.quasiMeasurePreserving_fst (ν := gridLaw)).ae h

/-- The expectation in Lemmas 6.4–6.6; dividing by the phase length normalizes the law. -/
def mean (f : Sample → ℝ) := (∫ g, f g ∂raw) / w

/-- Averaging a deterministic term in Sections 6.3–6.5 fixes its value. -/
theorem mean_const (c : ℝ) : mean (fun _ => c) = c := by
  rw [mean, integral_const, raw_univ, smul_eq_mul]
  field_simp [w_pos.ne']

/-- A samplewise comparison on the phase interval survives averaging in Sections 6.3–6.5. -/
theorem mean_mono {f h : Sample → ℝ} (hf : Integrable f raw) (hh : Integrable h raw)
    (le : ∀ g, Valid g → f g ≤ h g) : mean f ≤ mean h :=
  div_le_div_of_nonneg_right (integral_mono_ae hf hh (valid_ae.mono le)) w_pos.le

/-- Linearity of the normalized mean used to combine the Section 6.5 estimates. -/
theorem mean_add {f h : Sample → ℝ} (hf : Integrable f raw) (hh : Integrable h raw) :
    mean (fun g => f g + h g) = mean f + mean h := by simp only [mean,integral_add hf hh,add_div]

/-- Extraction of a deterministic scalar from a Section 6.5 average. -/
theorem mean_mul (c : ℝ) (f : Sample → ℝ) : mean (fun g => c * f g) = c * mean f := by
  simp only [mean, integral_const_mul]; ring

/-- Finite sums of integrable sample statistics commute with the Section 6.5 average. -/
theorem mean_sum {ι : Type*} (T : Finset ι) (f : ι → Sample → ℝ)
    (hf : ∀ i ∈ T, Integrable (f i) raw) :
    mean (fun g => ∑ i ∈ T, f i g) = ∑ i ∈ T, mean (f i) := by
  simp only [mean, integral_finsetSum T hf, Finset.sum_div]

/-- Display `phase` applied to a nonnegative statistic of the side and the cell labels.
The left side counts levels on a single coupled grid. -/
theorem integrate_levels (H : ℝ × Grid.Sample → ℝ≥0∞) (hm : Measurable H) :
    (∫⁻ g, ∑' k : ℤ, H (s g k,sampleAt k g.2) ∂raw) =
      ∫⁻ t in Ioi (0:ℝ), (∫⁻ v, H (t,v) ∂sampleLaw) / ENNReal.ofReal t := by
  have h₁ (k : ℤ) : Measurable (fun g : Sample => H (s g k,sampleAt k g.2)) :=
    hm.comp ((meas_side k).prodMk ((sample_marginal k).measurable.comp measurable_snd))
  rw [raw, lintegral_prod _ (Measurable.tsum h₁).aemeasurable, ← phase_lintegral _
    (hm.lintegral_prod_right' (ν := sampleLaw))]
  apply lintegral_congr
  intro τ
  rw [lintegral_tsum (f := fun (k : ℤ) (v : Outcome) => H (side τ k,sampleAt k v)) (fun k =>
    ((h₁ k).comp (f := fun v : Outcome => (τ,v)) (measurable_const.prodMk measurable_id)).aemeasurable)]
  exact tsum_congr fun k => (sample_marginal k).lintegral_comp
    (hm.comp (f := fun v : Grid.Sample => (side τ k,v)) (measurable_const.prodMk measurable_id))

/-- A fixed-scale hit or separation indicator, according to the Boolean parameter. -/
def pairIndicator (c : Bool) (x y : ℂ) (t : ℝ) (v : Grid.Sample) : ℝ :=
  if (label t v x = label t v y) ↔ c = true then 1 else 0

/-- The common-cell and separation tests in Lemmas 6.4–6.5 are jointly measurable. -/
private theorem pair_meas (c : Bool) (x y : ℂ) :
    Measurable (fun p : ℝ × Grid.Sample => pairIndicator c x y p.1 p.2) := by
  cases c <;> simp only [pairIndicator, Bool.false_eq_true, iff_false, iff_true]
  · exact Measurable.ite (measurableSet_eq_fun (measurable_label x) (measurable_label y)).compl
      measurable_const measurable_const
  · exact Measurable.ite (measurableSet_eq_fun (measurable_label x) (measurable_label y))
      measurable_const measurable_const

/-- Each one-scale indicator in Lemmas 6.4–6.5 is integrable. -/
private theorem pair_int (c : Bool) (x y : ℂ) (t : ℝ) :
    Integrable (pairIndicator c x y t) sampleLaw :=
  Integrable.of_bound ((pair_meas c x y).comp (f := fun v : Grid.Sample => (t,v))
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (.of_forall fun v => by unfold pairIndicator; split <;> norm_num)

/-- The conditional hit and separation probabilities used in Lemmas 6.4–6.5. -/
private theorem pair_expect (c : Bool) (x y : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ v, pairIndicator c x y t v ∂sampleLaw) = if c then F (‖x-y‖/t) else 1 - F (‖x-y‖/t) := by
  have hh : (∫ v, pairIndicator true x y t v ∂sampleLaw) = F (‖x-y‖/t) := by
    simpa [pairIndicator] using sameCell_probability ht x y
  cases c
  · have he (v) : pairIndicator false x y t v = 1 - pairIndicator true x y t v := by
      by_cases h : label t v x = label t v y <;> simp [pairIndicator,h]
    simp only [he, integral_sub (integrable_const _) (pair_int true x y t), integral_const,
      probReal_univ, one_smul, hh, Bool.false_eq_true, if_false]
  · exact hh

/-- The count used in the two expectation estimates. The scale must belong to `I` and
the prescribed pair must be together (true) or separated (false). -/
def countAt (c : Bool) (I : Set ℝ) (x y : ℂ) (g : Sample) (k : ℤ) : ℝ≥0∞ :=
  if s g k ∈ I then ENNReal.ofReal (pairIndicator c x y (s g k) (sampleAt k g.2)) else 0

/-- Display `phase` turns the expected hit or separation count in Lemmas 6.4–6.5 into a side integral. -/
theorem count_integral (c : Bool) (I : Set ℝ) (hI : MeasurableSet I) (x y : ℂ) :
    (∫⁻ g, ∑' k : ℤ, countAt c I x y g k ∂raw) =
      ∫⁻ t in I ∩ Ioi (0:ℝ), ENNReal.ofReal ((if c then F (‖x-y‖/t) else 1-F (‖x-y‖/t))/t) := by
  let H (p : ℝ × Grid.Sample) := if p.1 ∈ I then ENNReal.ofReal (pairIndicator c x y p.1 p.2) else 0
  have hm : Measurable H := Measurable.ite (hI.preimage measurable_fst) (pair_meas c x y).ennreal_ofReal
    measurable_const
  rw [show (fun g => ∑' k : ℤ, countAt c I x y g k) = (fun g => ∑' k : ℤ, H (s g k,sampleAt k g.2)) from rfl,
    integrate_levels H hm, ← Measure.restrict_restrict hI, ← lintegral_indicator hI]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases h : t ∈ I
  · rw [show (fun v => H (t,v)) = fun v => ENNReal.ofReal (pairIndicator c x y t v) by simp [H,h],
      ← ofReal_integral_eq_lintegral_ofReal (pair_int _ _ _ _) (.of_forall fun v => by
        dsimp only [Pi.zero_apply,pairIndicator]; split <;> norm_num),
      pair_expect _ _ _ ht, indicator_of_mem h, ENNReal.ofReal_div_of_pos ht]
  · simp [H,h]

/-- Expected number of shared cells up to a finite cutoff, in the normalization of Lemma 6.5(iii). -/
theorem common_count {x y : ℂ} (hxy : x ≠ y) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ g, ∑' k : ℤ, countAt true (Iic R) x y g k ∂raw) =
      ENNReal.ofReal (truncatedCount ‖x-y‖ R) := by
  rw [count_integral _ _ measurableSet_Iic]
  have he : Iic R ∩ Ioi (0:ℝ) = Ioc 0 R := by ext; simp [and_comm]
  rw [he,truncatedCount,intervalIntegral.integral_of_le hR,
    ofReal_integral_eq_lintegral_ofReal (integrable_truncated (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) R)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using div_nonneg (F_mem _).1 ht.1.le)]
  rfl

/-- Beyond four radii the separation probability in Lemma 6.4 is bounded by
four times the radius divided by the side. Its phase integral is at most one. -/
private theorem separation_tail (x : ℂ) (hx : x ≠ 0) :
    (∫⁻ t in Ioi (4*‖x‖), ENNReal.ofReal ((1-F (‖x-(-x)‖/t))/t)) ≤ ENNReal.ofReal 1 := by
  have hr : 0 < 4*‖x‖ := mul_pos (by norm_num) (norm_pos_iff.mpr hx)
  let f (t : ℝ) := (4*‖x‖)*t^(-2:ℝ)
  have hi : IntegrableOn f (Ioi (4*‖x‖)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr).const_mul _
  have hev : (∫ t in Ioi (4*‖x‖), f t) = 1 := by
    dsimp [f]
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hr]
    norm_num [Real.rpow_neg_one]
    field_simp [norm_ne_zero_iff.mpr hx]
  rw [← hev, ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by positivity) (rpow_nonneg (hr.trans ht).le _))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := hr.trans ht
  apply ENNReal.ofReal_le_ofReal
  simp only [sub_neg_eq_add,← two_mul x,norm_mul,Complex.norm_ofNat]
  have hh := F_lower (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg x)) ht'.le)
  dsimp [f]
  rw [Real.rpow_neg ht'.le,Real.rpow_two]
  calc
    _ ≤ (2*(2*‖x‖/t))/t := div_le_div_of_nonneg_right (by linarith) ht'.le
    _ = _ := by ring

/-- The linear trace loss in Lemma 6.4 per signed point, after averaging the phase. -/
def traceLoss : ℝ := log (4/b) + 1

/-- The middle interval in the trace-loss proof of Lemma 6.4 has positive log-length. -/
theorem traceLoss_nonneg : 0 ≤ traceLoss := by
  have hb : b ≤ 4 := by
    unfold b; rw [div_le_iff₀ (by positivity [a_pos])]; unfold a; nlinarith [sqrt_nonneg (2:ℝ)]
  exact add_nonneg (log_nonneg ((one_le_div b_pos).mpr hb)) zero_le_one

/-- Lemma 6.4 splits the possible losses at four radii. The middle interval has
logarithmic length log(4/b), and integrating the dyadic tail costs at most one. -/
theorem separated_count (x : ℂ) (hx : x ≠ 0) :
    (∫⁻ g, ∑' k : ℤ, countAt false (Ioi (b*‖x‖)) x (-x) g k ∂raw) ≤ ENNReal.ofReal traceLoss := by
  let l := b*‖x‖
  let r := 4*‖x‖
  have hl : 0 < l := mul_pos b_pos (norm_pos_iff.mpr hx)
  have hb : b ≤ 4 := by
    unfold b; rw [div_le_iff₀ (by positivity [a_pos])]; unfold a; nlinarith [sqrt_nonneg (2:ℝ)]
  have hlr : l ≤ r := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have h₀ : (0:ℝ) ∉ uIcc l r := by rw [uIcc_of_le hlr]; intro h; exact hl.not_ge h.1
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume l r :=
    (continuousOn_inv₀.mono (fun _ ht he => h₀ (he ▸ ht))).intervalIntegrable
  have he : log (4/b) = ∫ t in Ioc l r, t⁻¹ := by
    rw [← intervalIntegral.integral_of_le hlr,integral_inv h₀]
    congr 1; dsimp [r,l]; field_simp [b_pos.ne',norm_ne_zero_iff.mpr hx]
  rw [count_integral _ _ measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hl.le)]
  change (∫⁻ t in Ioi l, ENNReal.ofReal ((1-F (‖x-(-x)‖/t))/t)) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi hlr,lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    traceLoss,ENNReal.ofReal_add (log_nonneg ((one_le_div b_pos).mpr hb)) zero_le_one]
  apply add_le_add _ (separation_tail x hx)
  rw [he,ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlr).mp hi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (inv_nonneg.mpr (hl.trans ht.1).le))]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  apply ENNReal.ofReal_le_ofReal
  rw [← one_div]
  exact div_le_div_of_nonneg_right (by linarith [(F_mem (‖x-(-x)‖/t)).1]) (hl.trans ht.1).le

end
end AngularRank.Whitney
