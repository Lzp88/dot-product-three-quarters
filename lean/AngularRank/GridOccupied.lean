import AngularRank.GridPlane
import AngularRank.GridLog
import AngularRank.GridPhase

/-! # Occupied cells and expected common-cell counts in Section 6.2 -/

namespace AngularRank.Grid

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Section 6.2, the signed points in the cell of a particular point. -/
def members (l : α → ℤ × ℤ) (p : α) := Finset.univ.filter fun q => l q = l p

omit [DecidableEq α] in
/-- Section 6.2, membership in the cell of a point is equality of grid labels. -/
private theorem mem_members {l : α → ℤ × ℤ} {p q : α} : q ∈ members l p ↔ l q = l p := by
  simp [members]

private def present (A : Finset α) (l : α → ℤ × ℤ) : ℝ :=
  if 1 < A.card ∧ ∃ p, A = members l p then 1 else 0

/-- Probability that one occupied cell meets the configuration in exactly `A` at side `s`. -/
def weight (X : α → ℂ) (A : Finset α) (s : ℝ) : ℝ :=
  ∫ w, present A (fun p => label s w (X p)) ∂sampleLaw

omit [Fintype α] [DecidableEq α] in
/-- Display `Qdef`, joint measurability of the finite configuration of cell labels. -/
private theorem measurable_labels (X : α → ℂ) :
    Measurable (fun t : ℝ × Sample => fun p => label t.1 t.2 (X p)) :=
  measurable_pi_lambda _ fun p => measurable_label (X p)

omit [DecidableEq α] in
/-- Display `Qdef`, measurability of real statistics of the labels, whose range is countable. -/
private theorem stat_meas (X : α → ℂ) (g : (α → ℤ × ℤ) → ℝ) :
    Measurable (fun t : ℝ × Sample => g (fun p => label t.1 t.2 (X p))) :=
  (measurable_of_countable g).comp (measurable_labels X)

omit [DecidableEq α] in
/-- Display `Qdef`, bounded cell statistics are integrable at each fixed scale. -/
private theorem stat_int (X : α → ℂ) (s : ℝ) (g : (α → ℤ × ℤ) → ℝ)
    (hb : ∀ l, ‖g l‖ ≤ 1) : Integrable (fun w => g (fun p => label s w (X p))) sampleLaw := by
  exact Integrable.of_bound ((stat_meas X g).comp (f := fun w : Sample => (s, w))
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1 (.of_forall fun _ => hb _)

/-- Display `Qdef`, integrability of the indicator for a given occupied class. -/
private theorem present_int (X : α → ℂ) (A : Finset α) (s : ℝ) :
    Integrable (fun w => present A (fun p => label s w (X p))) sampleLaw :=
  stat_int X s _ (fun l => by unfold present; split <;> norm_num)

/-- Display `Qdef`, the probability of an occupied class is measurable in the side length. -/
private theorem weight_meas (X : α → ℂ) (A : Finset α) : Measurable (weight X A) :=
  (stat_meas X (present A)).stronglyMeasurable.integral_prod_right.measurable

/-- Display `Qdef`, fixed-scale occupied-class probabilities are nonnegative. -/
private theorem weight_nonneg (X : α → ℂ) (A : Finset α) (s : ℝ) : 0 ≤ weight X A s :=
  integral_nonneg fun _ => by unfold present; split <;> norm_num

/-- Section 6.2, the product of two membership indicators in a cell. -/
def together (A : Finset α) (p q : α) : ℝ := if p ∈ A ∧ q ∈ A then 1 else 0

/-- Lemma 6.2(b), two distinct points with equal labels determine exactly one occupied cell. -/
private theorem count_pair (l : α → ℤ × ℤ) {p q : α} (hpq : p ≠ q) :
    ∑ A : Finset α, present A l * together A p q = if l p = l q then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single (members l p)]
  · by_cases h : l p = l q
    · have hm : 1 < (members l p).card := Finset.one_lt_card.mpr
        ⟨p, mem_members.mpr rfl, q, mem_members.mpr h.symm, hpq⟩
      simp [present, together, hm, mem_members, h, show ∃ a, members l p = members l a from ⟨p, rfl⟩]
    · simp [together, mem_members, h, Ne.symm h]
  · intro A _ hA
    unfold present together
    split_ifs with h h' <;> try norm_num
    obtain ⟨_, a, rfl⟩ := h
    have ha := mem_members.mp h'.1
    apply False.elim (hA _)
    ext t
    simp only [mem_members, ha]
  · simp

/-- Lemma 6.2(b), averaging the occupied cells containing a fixed pair gives `F`. -/
private theorem weight_pair (X : α → ℂ) {s : ℝ} (hs : 0 < s) {p q : α} (hpq : p ≠ q) :
    ∑ A : Finset α, weight X A s * together A p q = F (‖X p - X q‖ / s) := by
  simp only [weight, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun A _ => (present_int X A s).mul_const (together A p q))]
  simp_rw [count_pair _ hpq]
  exact sameCell_probability hs _ _

private def same (p q : α) (l : α → ℤ × ℤ) : ℝ := if l p = l q then 1 else 0

omit [DecidableEq α] in
/-- Section 6.2, integrability of the indicator that two signed points share a cell. -/
private theorem same_int (X : α → ℂ) (s : ℝ) (p q : α) :
    Integrable (fun w => same p q (fun t => label s w (X t))) sampleLaw :=
  stat_int X s _ fun l => by unfold same; split <;> norm_num

/-- The finiteness proof after `Qdef`, using two points in an occupied class. -/
private theorem weight_le_common (X : α → ℂ) {A : Finset α} {p q : α}
    (hp : p ∈ A) (hq : q ∈ A) {s : ℝ} (hs : 0 < s) :
    weight X A s ≤ F (‖X p - X q‖ / s) := by
  rw [← sameCell_probability hs]
  apply integral_mono (present_int X A s) (same_int X s p q)
  intro w
  dsimp only [present, same]
  split_ifs with h h' <;> try norm_num
  obtain ⟨_, a, ha⟩ := h
  rw [ha] at hp hq
  exact False.elim (h' ((mem_members.mp hp).trans (mem_members.mp hq).symm))

/-- The finiteness proof after `Qdef`, using an inside pair and a separated pair. -/
private theorem weight_finite (X : α → ℂ) (hX : Function.Injective X) {A : Finset α}
    (hA : A ≠ Finset.univ) : IntegrableOn (fun s => weight X A s / s) (Ioi 0) := by
  classical
  by_cases hcard : 1 < A.card
  case neg =>
    simp [weight, present, hcard]
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨b, hb⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hA)
  apply integrable_occupied_weight (weight_meas X A) (norm_pos_iff.mpr (sub_ne_zero.mpr (hX.ne hpq)))
    (norm_nonneg (X p - X b)) (fun s _ => weight_nonneg _ _ _)
  · exact fun _ hs => weight_le_common X hp hq hs
  · intro s hs
    rw [← sameCell_probability hs]
    have H := integral_mono (μ := sampleLaw) (present_int X A s)
      ((integrable_const (1 : ℝ)).sub (same_int X s p b)) (show
        (fun w => present A (fun t => label s w (X t))) ≤
        (fun w => 1 - same p b (fun t => label s w (X t))) from by
          intro w
          dsimp only [present, same]
          split_ifs with h h' <;> try norm_num
          obtain ⟨_, a, ha⟩ := h
          rw [ha] at hp hb
          have he := mem_members.mp hp
          exact hb (mem_members.mpr (h'.symm.trans he)))
    change weight X A s ≤ ∫ w, (1 : ℝ) - same p b (fun t => label s w (X t)) ∂sampleLaw at H
    rw [integral_sub (integrable_const _) (same_int X s p b)] at H
    simpa only [integral_const, probReal_univ, one_smul, same] using H

/-- Section 6.2, the scale-integrated weight of an occupied proper subset. A cell containing
every signed point has zero signed vector, so its weight in the correction is set to zero. -/
def mass (X : α → ℂ) (A : Finset α) : ℝ :=
  if A = Finset.univ then 0 else ∫ s in Ioi (0 : ℝ), weight X A s / s

/-- Nonnegativity of each coefficient in the occupied-cell sum of display `Qdef`. -/
theorem mass_nonneg (X : α → ℂ) (A : Finset α) : 0 ≤ mass X A := by
  unfold mass
  split
  · rfl
  · exact setIntegral_nonneg measurableSet_Ioi fun s hs => div_nonneg (weight_nonneg _ _ _) hs.le

/-- Section 6.2, the indicator that the signed points in some occupied cell at level `k`
are exactly `A`, evaluated on one realization of the nested grid. -/
def occupiedAt (X : α → ℂ) (A : Finset α) (τ : ℝ) (w : Outcome) (k : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (present A (fun p => gridLabel τ w k (X p)))

/-- Display `Qdef`: each proper occupied-set coefficient is `log 2` times its expected
number of occurrences on the joint grid. Integration over the phase is unnormalized. -/
theorem mass_eq_expected_count (X : α → ℂ) (hX : Function.Injective X)
    {A : Finset α} (hA : A ≠ Finset.univ) :
    ENNReal.ofReal (mass X A) =
      ∫⁻ τ in Ioc 0 (Real.log 2), ∫⁻ w, ∑' k : ℤ, occupiedAt X A τ w k ∂gridLaw := by
  have hm (s : ℝ) : Measurable (fun w : Sample =>
      ENNReal.ofReal (present A (fun p => label s w (X p)))) :=
    ((stat_meas X (present A)).comp (f := fun w : Sample => (s, w))
      (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have he (τ : ℝ) (k : ℤ) :
      ENNReal.ofReal (weight X A (side τ k)) = ∫⁻ w, occupiedAt X A τ w k ∂gridLaw := by
    rw [weight, ofReal_integral_eq_lintegral_ofReal (present_int _ _ _)
      (.of_forall fun _ => by dsimp only [Pi.zero_apply, present]; split <;> norm_num)]
    exact ((sample_marginal k).lintegral_comp (hm _)).symm
  rw [mass, if_neg hA, ofReal_integral_eq_lintegral_ofReal (weight_finite X hX hA) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact div_nonneg (weight_nonneg X A s) hs.le)]
  calc
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (weight X A s) / ENNReal.ofReal s := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact ENNReal.ofReal_div_of_pos hs
    _ = ∫⁻ τ in Ioc 0 (Real.log 2), ∑' k : ℤ, ENNReal.ofReal (weight X A (side τ k)) :=
      (phase_lintegral _ (weight_meas X A).ennreal_ofReal).symm
    _ = _ := by
      apply lintegral_congr
      intro τ
      simp_rw [he]
      exact (lintegral_tsum (fun k : ℤ => ((hm (side τ k)).comp (sample_marginal k).measurable).aemeasurable)).symm

/-- The occupied-cell coefficients in the truncated matrices in the proof of Lemma 6.2(c). -/
def truncMass (X : α → ℂ) (A : Finset α) (S : ℝ) := ∫ s in Ioc 0 S, weight X A s / s

/-- Truncation in Lemma 6.2(c) preserves nonnegativity of every occupied-cell weight. -/
theorem truncMass_nonneg (X : α → ℂ) (A : Finset α) (S : ℝ) : 0 ≤ truncMass X A S :=
  setIntegral_nonneg measurableSet_Ioc fun s hs => div_nonneg (weight_nonneg X A s) hs.1.le

/-- Lemma 6.2(c), finite truncations also include the class containing all points. -/
private theorem weight_locally_finite (X : α → ℂ) (hX : Function.Injective X)
    (A : Finset α) (S : ℝ) : IntegrableOn (fun s => weight X A s / s) (Ioc 0 S) := by
  by_cases hcard : 1 < A.card
  case neg => simp [weight, present, hcard]
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
  apply (integrable_truncated (norm_pos_iff.mpr (sub_ne_zero.mpr (hX.ne hpq))) S).mono'
    ((weight_meas X A).div measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change ‖weight X A s / s‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (weight_nonneg _ _ _) hs.1.le)]
  exact div_le_div_of_nonneg_right (weight_le_common X hp hq hs.1) hs.1.le

/-- Entrywise convergence of the proper occupied weights used in Lemma 6.2(c). -/
theorem truncMass_limit (X : α → ℂ) (hX : Function.Injective X) {A : Finset α}
    (hA : A ≠ Finset.univ) : Tendsto (truncMass X A) atTop (𝓝 (mass X A)) := by
  rw [mass, if_neg hA]
  apply (intervalIntegral_tendsto_integral_Ioi 0 (weight_finite X hX hA) tendsto_id).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hS
  exact intervalIntegral.integral_of_le hS

/-- The truncated common-cell count in Lemma 6.2(c), including every occupied cell. -/
theorem truncMass_pair (X : α → ℂ) (hX : Function.Injective X) {p q : α} (hpq : p ≠ q)
    {S : ℝ} (hS : 0 ≤ S) :
    ∑ A : Finset α, truncMass X A S * together A p q = ∫ s in (0 : ℝ)..S, F (‖X p - X q‖ / s) / s := by
  simp only [truncMass, ← integral_mul_const, intervalIntegral.integral_of_le hS]
  rw [← integral_finsetSum _ (fun A _ => (weight_locally_finite X hX A S).mul_const (together A p q))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  dsimp only
  rw [← weight_pair X hs.1 hpq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  ring

/-- The difference of two common-cell counts in Lemma 6.2. The full cell contributes zero
to the difference at every scale. All proper occupied classes have finite integrated weight. -/
theorem mass_pair_diff (X : α → ℂ) (hX : Function.Injective X) {p q a b : α}
    (hpq : p ≠ q) (hab : a ≠ b) :
    ∑ A : Finset α, mass X A * (together A p q - together A a b) =
      Real.log (‖X a - X b‖ / ‖X p - X q‖) := by
  let c (A : Finset α) := together A p q - together A a b
  have hc : c Finset.univ = 0 := by simp [c, together]
  have hi (A : Finset α) : IntegrableOn (fun s => (weight X A s / s) * c A) (Ioi 0) := by
    by_cases h : A = Finset.univ
    · simp [h, hc]
    · exact (weight_finite X hX h).mul_const _
  have he (A : Finset α) : mass X A * c A = ∫ s in Ioi (0 : ℝ), (weight X A s / s) * c A := by
    rw [integral_mul_const, mass]
    split <;> simp_all
  change ∑ A, mass X A * c A = _
  simp_rw [he]
  rw [← integral_finsetSum _ (fun A _ => hi A), ← (grid_log_diff
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hX.ne hpq))) (norm_pos_iff.mpr (sub_ne_zero.mpr (hX.ne hab)))).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change ∑ A, weight X A s / s * c A = (F (‖X p - X q‖ / s) - F (‖X a - X b‖ / s)) / s
  rw [← weight_pair X hs hpq, ← weight_pair X hs hab, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A _
  dsimp [c]
  ring

end
end AngularRank.Grid
