import AngularRank.WhitneyGrid
import AngularRank.WhitneyAnnuli

/-! # Lemma 6.6. Opposite mass and root occupancy -/

namespace AngularRank.Whitney
open Grid Real Set MeasureTheory Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The root-pair count of Lemma 6.6 is nonnegative on each realization. -/
theorem S_nonneg (z : Fin n → ℂ) (g : Sample) : 0 ≤ S z g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> norm_num

/-- The opposite mass of Lemma 6.6 is nonnegative on each realization. -/
theorem B_nonneg (z : Fin n → ℂ) (g : Sample) : 0 ≤ B z g := by
  have hh := Finset.sum_nonneg (s := Finset.univ) fun i _ => Finset.sum_nonneg (s := Finset.univ)
    fun j _ => depth_nonneg (signedPoint z) g (i,true) (j,false)
  rw [opposite_sum] at hh; linarith

/-- The imbalance mass used to absorb the root errors in Lemma 6.6 is nonnegative. -/
theorem D_nonneg (z : Fin n → ℂ) (g : Sample) : 0 ≤ D z g := by
  rw [D_stat]; exact mul_nonneg w_pos.le (stat_nonneg _ (fun A => sq_nonneg _) _)

/-- The root-pair count averaged in Lemma 6.6 is integrable, including pairs from singleton roots. -/
theorem integrable_S {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) : Integrable (S z) raw := by
  apply integrable_finsetSum
  intro p _
  apply integrable_finsetSum
  intro q _
  have hh : MeasurableSet {g : Sample | root g (signedPoint z p) = root g (signedPoint z q)} := by
    simp_rw [root_eq_iff (signed_nonzero hz p) (signed_nonzero hz q),ofPred_exists]
    exact MeasurableSet.iUnion fun k => (measurable_admissible k _).inter
      (measurableSet_eq_fun (meas_lab k _) (meas_lab k _))
  apply Integrable.of_bound (Measurable.ite hh measurable_const measurable_const).aestronglyMeasurable 1
  exact .of_forall fun g => by split <;> norm_num

/-- The oriented-depth sum gives integrability of the opposite mass in Lemma 6.6. -/
theorem integrable_B (z : Fin n → ℂ) : Integrable (B z) raw := by
  have he (g : Sample) : B z g = 2*∑ i, ∑ j, depth (signedPoint z) g (i,true) (j,false) := by
    rw [opposite_sum]; ring
  rw [funext he]
  exact (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_depth _ (by simp)).const_mul _

/-- The means of the nonnegative forest statistics in Sections 6.4–6.5 are nonnegative. -/
theorem mean_nonneg {f : Sample → ℝ} (hf : ∀ g, 0 ≤ f g) : 0 ≤ mean f :=
  div_nonneg (integral_nonneg hf) w_pos.le

/-- Lemma 6.6, first combining the two samplewise inequalities, and then averaging.
The near-pair count in the second conclusion holds on every grid. -/
theorem opposite_mass_root_occupancy {z : Fin n → ℂ} (hn : 2 ≤ n) (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) :
    mean (B z) + mean (S z) ≤ 128*(total (correction z) + zValue (planarW z)) ∧
    ∀ κ : ℝ, 0 < κ → ∀ g, nearCount z κ ≤ annulusConstant κ * S z g := by
  refine ⟨?_,fun κ _ g => annulus_pairs z hz g κ⟩
  let Z := zValue (planarW z)
  have hZ : 0 ≤ Z := zValue_nonneg _
  have sample (g : Sample) (hg : Valid g) : B z g + S z g ≤ 64*(D z g + (Z+n)) := by
    have h₁ := (sample_projection hn hz hd hg).2
    change B z g ≤ 8*Z + D z g/2 + 2*c₀*S z g at h₁
    have h₂ := root_occupancy hz (signedPoint_injective hz hd) hg
    have hs := S_nonneg z g
    have hd' := D_nonneg z g
    have hc := mul_le_mul_of_nonneg_right c₀_bounds.2 hs
    have hw := mul_le_mul_of_nonneg_right w_bounds.1 hs
    have hw' := mul_le_mul_of_nonneg_right w_bounds.2 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have he := mean_mono ((integrable_B z).add (integrable_S hz))
    (((integrable_D z).add (integrable_const (Z+n))).const_mul 64) sample
  change mean (fun g => B z g + S z g) ≤ mean (fun g => 64*(D z g+(Z+n))) at he
  rw [mean_add (integrable_B z) (integrable_S hz),mean_mul,mean_add (integrable_D z) (integrable_const _),mean_const] at he
  have hD := (forest_and_grid hz hd).1
  change _ ≤ 128*(total (correction z) + Z)
  linarith [Nat.cast_nonneg (α := ℝ) n]

end
end AngularRank.Whitney
