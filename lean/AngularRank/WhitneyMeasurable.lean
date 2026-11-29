import AngularRank.WhitneyGeometry

/-! # Measurability of the Whitney construction in Section 6.3 -/

namespace AngularRank.Whitney
open Grid Real Set MeasureTheory
noncomputable section

/-- Measurability of the side cutoff in the expectations of Section 6.3. -/
@[fun_prop] theorem meas_side (k : ℤ) : Measurable (fun g : Sample => s g k) := by
  unfold s side
  fun_prop

/-- Measurability of a realized level label in Lemma 6.4. -/
@[fun_prop] theorem meas_lab (k : ℤ) (x : ℂ) : Measurable (fun g : Sample => lab g k x) :=
  (measurable_label x).comp (f := fun g : Sample => (s g k, sampleAt k g.2))
    ((meas_side k).prodMk ((sample_marginal k).measurable.comp measurable_snd))

/-- Lower corner in rotated coordinates of the half-open square in Section 6.3. -/
def lower (g : Sample) (k : ℤ) (x : ℂ) : ℂ :=
  ⟨s g k * ((lab g k x).1 + shift g.2.2.1 k), s g k * ((lab g k x).2 + shift g.2.2.2 k)⟩

/-- The position of the lower square corner is measurable for the Section 6.3 averages. -/
private theorem meas_lower (k : ℤ) (x : ℂ) : Measurable (fun g : Sample => lower g k x) := by
  have h₁ : Measurable (fun g : Sample => shift g.2.2.1 k) := (uniform_shift k).measurable.comp (f := fun g : Sample => g.2.2.1)
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h₂ : Measurable (fun g : Sample => shift g.2.2.2 k) := (uniform_shift k).measurable.comp (f := fun g : Sample => g.2.2.2)
    (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have he : (fun g : Sample => lower g k x) = fun g => ((lower g k x).re : ℂ) +
      ((lower g k x).im : ℂ) * Complex.I := funext fun g => (Complex.re_add_im _).symm
  rw [he]
  unfold lower
  fun_prop

/-- Local coordinates for the half-open squares of Section 6.3. -/
private def unitBox : Set ℂ := {t | t.re ∈ Ico 0 1 ∧ t.im ∈ Ico 0 1}

/-- The two coordinate inequalities for membership in a realized Section 6.3 square. -/
private theorem axes_iff (g : Sample) (k : ℤ) (x y : ℂ) :
    lab g k y = lab g k x ↔
    ((rotation g)*y).re ∈ Ico (lower g k x).re ((lower g k x).re + s g k) ∧
    ((rotation g)*y).im ∈ Ico (lower g k x).im ((lower g k x).im + s g k) := by
  nth_rw 1 [lab_axes g k y]
  rw [Prod.ext_iff]
  simp only [cell_eq_iff (side_pos g k), lower, mem_Ico, mul_add, mul_one]

/-- Admissibility in Section 6.3 expressed on a fixed half-open unit square. -/
private theorem offset_test (g : Sample) (k : ℤ) (x : ℂ) :
    Admissible g k x ↔ ∀ t : unitBox, s g k ≤ a * ‖lower g k x + (s g k : ℂ) * t.val‖ := by
  have hs := side_pos g k
  have hrot : rotation g ≠ 0 := fun h => by simpa [h] using norm_rotation g
  constructor
  · intro h t
    let p := lower g k x + (s g k : ℂ) * t.val
    let y := (rotation g)⁻¹ * p
    have hy : rotation g * y = p := by simp [y, hrot]
    have ht := t.property
    obtain ⟨⟨hr, hr'⟩, ⟨hi, hi'⟩⟩ := ht
    have hin : lab g k y = lab g k x := by
      rw [axes_iff,hy]
      simp only [p, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, mem_Ico]
      constructor <;> constructor <;> nlinarith
    simpa [y, norm_mul, norm_inv, norm_rotation, p] using h y hin
  · intro h y hy
    let t : ℂ := ⟨((rotation g * y).re - (lower g k x).re) / s g k,
      ((rotation g * y).im - (lower g k x).im) / s g k⟩
    obtain ⟨hr,hi⟩ := (axes_iff g k x y).mp hy
    have ht : t ∈ unitBox :=
      ⟨⟨div_nonneg (sub_nonneg.mpr hr.1) hs.le, (div_lt_one hs).mpr (by linarith [hr.2])⟩,
       ⟨div_nonneg (sub_nonneg.mpr hi.1) hs.le, (div_lt_one hs).mpr (by linarith [hi.2])⟩⟩
    have he : lower g k x + (s g k : ℂ) * t = rotation g * y := by
      apply Complex.ext <;> simp only [t, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
        field_simp <;> ring
    simpa only [he, norm_mul, norm_rotation, one_mul] using h ⟨t,ht⟩

/-- Admissibility in Section 6.3 is a measurable event. Each local-coordinate test is
closed as a condition on the side and lower corner, even on half-open cell boundaries. -/
theorem measurable_admissible (k : ℤ) (x : ℂ) : MeasurableSet {g : Sample | Admissible g k x} := by
  let B : Set (ℝ × ℂ) := {p | ∀ t : unitBox, p.1 ≤ a * ‖p.2 + (p.1 : ℂ) * t.val‖}
  have hB : IsClosed B := by
    simp only [B, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_le continuous_fst (by fun_prop)
  have he : {g : Sample | Admissible g k x} = (fun g : Sample => (s g k,lower g k x)) ⁻¹' B :=
    Set.ext fun g => offset_test g k x
  exact he ▸ hB.measurableSet.preimage ((meas_side k).prodMk (meas_lower k x))

end
end AngularRank.Whitney
