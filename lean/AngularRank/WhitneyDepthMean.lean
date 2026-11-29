import AngularRank.WhitneyAverage
import AngularRank.WhitneyProjection

/-! # The expected depth estimate of Lemma 6.5 -/

namespace AngularRank.Whitney
open Grid Real Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section

/-- The lower size bound in display `root` ensures that all smaller cells through a nonzero point are admissible. -/
theorem admissible_of_small {g : Sample} {k : ℤ} {x : ℂ} (hx : x ≠ 0)
    (h : s g k ≤ b*‖x‖) : Admissible g k x := by
  apply (adm_iff hx).mpr
  by_contra! h'
  exact (not_lt_of_ge ((side_mono g) h'.le)) (h.trans_lt (root_bounds g hx).1)

/-- The truncated common-cell indicator in Lemma 6.5(iii) as a test on the realized labels. -/
theorem count_true (I : Set ℝ) (x y : ℂ) (g : Sample) (k : ℤ) :
    countAt true I x y g k = if s g k ∈ I ∧ lab g k x = lab g k y then 1 else 0 := by
  by_cases hs : s g k ∈ I <;> by_cases hl : lab g k x = lab g k y <;>
    simp_all [countAt,pairIndicator,lab,gridLabel]

/-- The lost-cell separation indicator in Lemma 6.4 as a test on the realized labels. -/
theorem count_false (I : Set ℝ) (x y : ℂ) (g : Sample) (k : ℤ) :
    countAt false I x y g k = if s g k ∈ I ∧ lab g k x ≠ lab g k y then 1 else 0 := by
  by_cases hs : s g k ∈ I <;> by_cases hl : lab g k x = lab g k y <;>
    simp_all [countAt,pairIndicator,lab,gridLabel]

/-- The distinct-pair depth averaged in Lemma 6.5(iii) is integrable. -/
theorem integrable_depth {α : Type*} [Fintype α] [DecidableEq α] (X : α → ℂ)
    {p q : α} (hpq : p ≠ q) : Integrable (fun g => depth X g p q) raw := by
  simp_rw [depth_levels X _ hpq]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro k _
  have hm : MeasurableSet {g : Sample | Admissible g k (X p) ∧ lab g k (X p) = lab g k (X q)} :=
    (measurable_admissible k (X p)).inter (measurableSet_eq_fun (meas_lab k (X p)) (meas_lab k (X q)))
  apply Integrable.of_bound (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable 1
  exact .of_forall fun g => by split <;> norm_num

/-- Section 6.3, every common cell below the larger lower Whitney radius contributes
to the depth of the pair on the same sample. -/
theorem truncated_le_mean_depth {α : Type*} [Fintype α] [DecidableEq α] (X : α → ℂ)
    (hX : Function.Injective X) (hn : ∀ p, X p ≠ 0) {p q : α} (hpq : p ≠ q) :
    truncatedCount ‖X p-X q‖ (b*max ‖X p‖ ‖X q‖) ≤ mean (fun g => depth X g p q) := by
  let R := b*max ‖X p‖ ‖X q‖
  have hr : 0 ≤ R := mul_nonneg b_pos.le (le_max_of_le_left (norm_nonneg _))
  let f (g : Sample) := depth X g p q / w
  have hi : Integrable f raw := (integrable_depth X hpq).div_const _
  have hn' (g : Sample) : 0 ≤ f g := div_nonneg (depth_nonneg ..) w_pos.le
  have he : mean (fun g => depth X g p q) = ∫ g, f g ∂raw := by simp [mean,f,integral_div]
  rw [he]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn')).mp
  rw [← common_count (hX.ne hpq) hr,ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn')]
  apply lintegral_mono_ae
  filter_upwards [valid_ae] with g hg
  have had (k) (hs : s g k ∈ Iic R) (hl : lab g k (X p) = lab g k (X q)) : Admissible g k (X p) := by
    change s g k ≤ b * max ‖X p‖ ‖X q‖ at hs
    rcases le_total ‖X p‖ ‖X q‖ with h | h
    · rw [max_eq_right h] at hs
      exact (adm_congr hl).mpr (admissible_of_small (hn _) hs)
    · rw [max_eq_left h] at hs
      exact admissible_of_small (hn _) hs
  let u (k : ℤ) := countAt true (Iic R) (X p) (X q) g k
  change (∑' k, u k) ≤ _
  have hu (k : ℤ) (hk : k ∉ window X) : u k = 0 := by
    unfold u
    rw [count_true]
    exact if_neg fun h => hk (in_window hX hg hpq (had k h.1 h.2) h.2)
  calc
    _ = ∑ k ∈ window X, u k := tsum_eq_sum hu
    _ ≤ _ := ?_
  simp only [u,count_true]
  simp only [f,depth_levels X g hpq,mul_div_cancel_left₀ _ w_pos.ne']
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by split <;> norm_num)]
  apply Finset.sum_le_sum
  intro k _
  split_ifs with hc ha ha <;> try simp_all

/-- The truncated common-cell count used in Lemma 6.5(iii) is nonnegative. -/
private theorem count_nonneg {d t : ℝ} (ht : 0 ≤ t) : 0 ≤ truncatedCount d t := by
  apply intervalIntegral.integral_nonneg ht
  intro s hs
  exact div_nonneg (F_mem _).1 hs.1

/-- The logarithmic additive error in part (iii) follows by averaging the dyadic count
through the logarithmic phase in Lemma 6.1. -/
theorem depth_comparison_mean {α : Type*} [Fintype α] [DecidableEq α] (X : α → ℂ)
    (hX : Function.Injective X) (hn : ∀ p, X p ≠ 0) {p q : α} (hpq : p ≠ q) :
    log (2 * max ‖X p‖ ‖X q‖ / ‖X p-X q‖) ≤ mean (fun g => depth X g p q) + c₁ := by
  let t := max ‖X p‖ ‖X q‖
  let d := ‖X p-X q‖
  have ht : 0 < t := (norm_pos_iff.mpr (hn p)).trans_le (le_max_left ..)
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (hX.ne hpq))
  have hR := mul_pos b_pos ht
  have hcnt := truncated_le_mean_depth X hX hn hpq
  change truncatedCount d (b*t) ≤ _ at hcnt
  have he : log (2*t/d) = log (2/b) + log (b*t/d) := by
    rw [← log_mul (by positivity [b_pos]) (by positivity)]
    congr 1; field_simp [b_pos.ne']
  change log (2*t/d) ≤ _
  rw [he,c₁]
  rcases le_total d (b*t) with h | h
  · obtain ⟨η,hη,_,he⟩ := grid_log_trunc hd h
    obtain ⟨θ,_,hθ,h₁⟩ := grid_log_trunc (r := 1) zero_lt_one le_rfl
    change truncatedCount d (b*t) = _ at he
    change truncatedCount 1 1 = _ at h₁
    simp only [log_one,sub_self,zero_add] at h₁
    rw [log_div hR.ne' hd.ne']
    norm_num at hθ
    linarith [w_bounds.1,count_nonneg (d := 1) zero_le_one]
  · have hh := log_nonpos (div_nonneg hR.le hd.le) ((div_le_one hd).mpr h)
    linarith [count_nonneg (d := d) hR.le,w_pos]

/-- Lemma 6.5, forest and W. The first two bounds hold for each realization and the
last uses the expectation of the opposite-sign depth. -/
theorem forest_and_W {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) {i j : Fin n} (hij : i ≠ j) :
    (∀ g, Valid g → root g (z i) = root g (-z j) →
      0 < depth (signedPoint z) g (i,true) (j,false) ∧
      depth (signedPoint z) g (i,true) (j,false) ≤ planarW z i j) ∧
    (∀ g, (root g (z i) = root g (z j) ∨ root g (-z i) = root g (-z j)) → planarW z i j ≤ c₀) ∧
    planarY z i j ≤ mean (fun g => depth (signedPoint z) g (i,true) (j,false)) + c₁ := by
  have hX := signedPoint_injective hz hd
  refine ⟨fun _ hg => opposite_depth hz hX hg hij,fun _ => same_sign hz hd hij,?_⟩
  simpa only [signedPoint,if_true,Bool.false_eq_true,if_false,norm_neg,sub_neg_eq_add,planarY] using
    depth_comparison_mean (signedPoint z) hX (signed_nonzero hz) (p := (i,true)) (q := (j,false)) (by simp)

end
end AngularRank.Whitney
