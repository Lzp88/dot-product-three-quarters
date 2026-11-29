import AngularRank.GridNested
import AngularRank.GridProfile
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor

/-! # The random rotated square grid of Section 6.1 -/

namespace AngularRank.Grid

open MeasureTheory Real Set
noncomputable section

/-- Section 6.1, a normalized uniform parameter for offsets, angle, or logarithmic phase. -/
def unitLaw : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Ioc]⟩

/-- Section 6.1, uniform physical offset divided by the current side length. -/
theorem uniform_shift (k : ℤ) : MeasurePreserving (fun u => shift u k) offsetLaw unitLaw := by
  have he := (AddCircle.measurePreserving_equivIoc 1 (a := 0)).comp (uniform_offset k)
  have hm := MeasurableEmbedding.subtype_coe (measurableSet_Ioc (a := (0 : ℝ)) (b := 0 + 1))
  apply MeasurePreserving.comp (g := Subtype.val) (f := _) _ he
  exact ⟨hm.measurable, by rw [hm.map_comap, Subtype.range_coe]; simp [unitLaw]⟩

/-- Section 6.1, normalized angle and the two independent offset coordinates at a fixed scale. -/
abbrev Sample := ℝ × ℝ × ℝ

/-- Section 6.1, product distribution after conditioning on the side length. -/
def sampleLaw : Measure Sample := unitLaw.prod (unitLaw.prod unitLaw)

instance : IsProbabilityMeasure sampleLaw :=
  (inferInstance : IsProbabilityMeasure (unitLaw.prod (unitLaw.prod unitLaw)))

/-- Section 6.1, a single rotation and two offset sequences for the entire hierarchy. -/
abbrev Outcome := ℝ × offsets × offsets

/-- Section 6.1, the joint law before sampling the independent logarithmic phase. -/
def gridLaw : Measure Outcome := unitLaw.prod (offsetLaw.prod offsetLaw)

instance : IsProbabilityMeasure gridLaw :=
  (inferInstance : IsProbabilityMeasure (unitLaw.prod (offsetLaw.prod offsetLaw)))

/-- Read the two offsets at level `k` while retaining the single common rotation. -/
def sampleAt (k : ℤ) (w : Outcome) : Sample := (w.1, shift w.2.1 k, shift w.2.2 k)

/-- The fixed-scale samples are marginals of one random rotation and two nested offset sequences. -/
theorem sample_marginal (k : ℤ) :
    MeasurePreserving (sampleAt k) gridLaw sampleLaw :=
  (MeasurePreserving.id unitLaw).prod ((uniform_shift k).prod (uniform_shift k))

/-- The coordinates of a point relative to the rotated axes in Section 6.1. -/
def coords (θ : ℝ) (z : ℂ) : ℝ × ℝ :=
  (z.re * cos θ - z.im * sin θ, z.re * sin θ + z.im * cos θ)

/-- Section 6.1, the pair of labels specifying the half-open square of a point. -/
def label (s : ℝ) (w : Sample) (z : ℂ) : ℤ × ℤ :=
  let p := coords (w.1 * (2 * π)) z
  (cell s w.2.1 p.1, cell s w.2.2 p.2)

/-- Section 6.1, the square containing `z` in an actual realization at scale `k`. -/
def gridLabel (τ : ℝ) (w : Outcome) (k : ℤ) (z : ℂ) := label (side τ k) (sampleAt k w) z

/-- Section 6.1, the parent label in each of the two axes of the rotated dyadic grid. -/
theorem parent_square (τ : ℝ) (w : Outcome) (k : ℤ) :
    ∃ b : ℤ × ℤ, ∀ z, gridLabel τ w (k + 1) z =
      (((gridLabel τ w k z).1 - b.1) / 2, ((gridLabel τ w k z).2 - b.2) / 2) := by
  obtain ⟨a, ha⟩ := parent_cell τ w.2.1 k
  obtain ⟨b, hb⟩ := parent_cell τ w.2.2 k
  exact ⟨(a, b), fun z => Prod.ext (ha _) (hb _)⟩

/-- Section 6.1, the cells containing two points stay together at every coarser scale. -/
theorem nested_cells (τ : ℝ) (w : Outcome) {k l : ℤ} (hkl : k ≤ l) {x y : ℂ}
    (h : gridLabel τ w k x = gridLabel τ w k y) : gridLabel τ w l x = gridLabel τ w l y := by
  induction l, hkl using Int.leInduction with
  | base => exact h
  | succ l _ ih =>
    obtain ⟨b, hb⟩ := parent_square τ w l
    rw [hb x, hb y, ih]

/-- Joint measurability in the side length, angle and offsets of the label of a signed point. -/
@[fun_prop] theorem measurable_label (z : ℂ) :
    Measurable (fun p : ℝ × Sample => label p.1 p.2 z) := by
  unfold label coords cell
  fun_prop

/-- Section 6.1, expressing the two projected displacements in polar coordinates. -/
private theorem pair_profile (θ s : ℝ) (x y : ℂ) :
    tent (((coords θ x).1 - (coords θ y).1) / s) * tent (((coords θ x).2 - (coords θ y).2) / s) =
      directionHit (‖x - y‖ / s) ((x - y).arg + θ) := by
  simp only [directionHit, coords, cos_add, sin_add]
  have h₁ := Complex.norm_mul_cos_arg (x - y)
  have h₂ := Complex.norm_mul_sin_arg (x - y)
  simp only [Complex.sub_re, Complex.sub_im] at h₁ h₂
  congr 2
  · linear_combination (norm := ring_nf) -(cos θ / s) * h₁ + (sin θ / s) * h₂
  · linear_combination (norm := ring_nf) -(sin θ / s) * h₁ - (cos θ / s) * h₂

/-- The conditional common-cell probability of Section 6.1, for arbitrary points in the plane. -/
theorem sameCell_probability {s : ℝ} (hs : 0 < s) (x y : ℂ) :
    (∫ w, (if label s w x = label s w y then (1 : ℝ) else 0) ∂sampleLaw) =
      F (‖x - y‖ / s) := by
  let f (w : Sample) := if label s w x = label s w y then (1 : ℝ) else 0
  have hm (z : ℂ) : Measurable (fun w => label s w z) :=
    (measurable_label z).comp (f := fun w : Sample => (s, w)) (measurable_const.prodMk measurable_id)
  have hf : Measurable f := by
    unfold f
    exact Measurable.ite (measurableSet_eq_fun (hm x) (hm y)) measurable_const measurable_const
  have hb (w : Sample) : ‖f w‖ ≤ 1 := by dsimp [f]; split <;> norm_num
  change (∫ w, f w ∂(unitLaw.prod (unitLaw.prod unitLaw))) = _
  rw [integral_prod _ (Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall hb))]
  have inner (a : ℝ) : (∫ p, f (a, p) ∂(unitLaw.prod unitLaw)) =
      directionHit (‖x - y‖ / s) ((x - y).arg + a * (2 * π)) := by
    rw [integral_prod (fun p : ℝ × ℝ => f (a, p)) (Integrable.of_bound
      (hf.comp (f := fun p : ℝ × ℝ => (a, p)) (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (.of_forall fun p => hb (a, p)))]
    simp only [unitLaw, ← intervalIntegral.integral_of_le zero_le_one, f, label]
    exact (uniform_sameSquare hs _ _).trans (pair_profile _ _ _ _)
  simp_rw [inner]
  let g := directionHit (‖x - y‖ / s)
  have hp : Function.Periodic g (2 * π) := by intro θ; simp [g, directionHit]
  change (∫ a in Ioc (0 : ℝ) 1, g ((x - y).arg + a * (2 * π))) = _
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_right (fun t => g ((x - y).arg + t)) (by positivity),
    zero_mul, one_mul, intervalIntegral.integral_comp_add_left, add_zero,
    hp.intervalIntegral_add_eq _ 0, zero_add]
  simp [F, g, div_eq_mul_inv, mul_comm]

end
end AngularRank.Grid
