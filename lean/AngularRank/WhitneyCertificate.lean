import AngularRank.WhitneyOccupancy
import AngularRank.Spreading

/-! # Section 6.5. The two certificate estimates at an infinite place -/

namespace AngularRank.Whitney
open Grid Real MeasureTheory
open scoped Classical
noncomputable section
variable {n : ℕ}

/-- The absolute near-pair cutoff in the joint estimate of Section 6.5. -/
def κ₀ : ℝ := 1+3*c₁

/-- The Section 6.5 cutoff includes all diagonal index pairs. -/
private theorem κ₀_ge_one : 1 ≤ κ₀ := by
  have hb : b ≤ 2 := by
    unfold b
    rw [div_le_iff₀ (by positivity [a_pos])]
    unfold a
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hh := log_nonneg ((one_le_div b_pos).mpr hb)
  unfold κ₀ c₁
  linarith [w_pos]

/-- A single numerical constant for both certificate budgets in Theorem 4.2. -/
def certificateConstant : ℝ :=
  max (max (15/4) (1+traceLoss)) (128 * max (3/2) (κ₀ * annulusConstant κ₀))

/-- Section 6.5, the trace estimate with multiplicity two, slope one half and unit defect. -/
theorem trace_estimate {z : Fin n → ℂ} (hn : 2 ≤ n) (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) :
    (correction z).trace ≤ (1/2)*total (correction z) +
      certificateConstant*matchingMax (fun i j => |planarW z i j|) + certificateConstant*n*1 := by
  let m := matchingMax (fun i j => |planarW z i j|)
  have h := mean_mono (integrable_N z) (((integrable_D z).const_mul (1/2)).add (integrable_const (15/2*m)))
    (fun g hg => by simpa [m,div_eq_inv_mul] using (sample_projection hn hz hd hg).1)
  change mean (N z) ≤ mean (fun g => (1/2)*D z g + (15/2)*m) at h
  rw [mean_add ((integrable_D z).const_mul _) (integrable_const _),mean_mul,mean_const] at h
  obtain ⟨hD,hN⟩ := forest_and_grid hz hd
  have hm : 15/4 ≤ certificateConstant := (le_max_left ..).trans (le_max_left ..)
  have hc : 1+traceLoss ≤ certificateConstant := (le_max_right ..).trans (le_max_left ..)
  change _ ≤ _ + certificateConstant*m + _
  linarith [mul_le_mul_of_nonneg_right hm (matchingMax_nonneg (fun i j => |planarW z i j|)),
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n), Nat.cast_nonneg (α := ℝ) n]

/-- The half-distance between log-radii is the pseudometric supplied to Lemma 3.3 in Section 6.5. -/
private theorem radial_pseudometric (z : Fin n → ℂ) : IsPseudometricMatrix (radialGap z) := by
  refine ⟨fun i j => div_nonneg (abs_nonneg _) (by norm_num),fun i j => ?_,fun i => ?_,fun i k j => ?_⟩
  · simp only [radialGap,abs_sub_comm (log ‖z i‖) (log ‖z j‖)]
  · simp [radialGap]
  · unfold radialGap
    linarith [abs_sub_le (log ‖z i‖) (log ‖z k‖) (log ‖z j‖)]

/-- Section 6.5, summing the pointwise split of W and then using the expected
opposite-sign mass and the samplewise near-pair bound. -/
theorem joint_radial {z : Fin n → ℂ} (hn : 2 ≤ n) (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) :
    total (radialGap z) + (n:ℝ)^2 + 3*total (planarW z) ≤
      certificateConstant * (total (correction z) + zValue (planarW z)) := by
  let L (i j : Fin n) (g : Sample) := depth (signedPoint z) g (i,true) (j,false)
  have intL (i j : Fin n) : Integrable (L i j) raw := integrable_depth _ (by simp)
  have pair (i j : Fin n) : radialGap z i j + 1 + 3*planarW z i j ≤
      3 * mean (L i j) + κ₀*(if |log ‖z i‖-log ‖z j‖| ≤ κ₀ then 1 else 0) := by
    by_cases hij : i = j
    · subst j
      have h₀ : L i i = fun _ => 0 := by
        funext g
        exact depth_of_separate_roots (signed_nonzero hz _) (signed_nonzero hz _) (antipode_roots (hz i))
      simpa [h₀,mean_const,radialGap,W_diag,κ₀_ge_one.trans' zero_le_one] using κ₀_ge_one
    have hs := (planar_split hz hd hij).2.1
    have hc := (forest_and_W hz hd hij).2.2
    change planarY z i j ≤ mean (L i j) + c₁ at hc
    rw [hs]
    by_cases h : |log ‖z i‖-log ‖z j‖| ≤ κ₀
    · rw [if_pos h,mul_one,κ₀]
      linarith [(radial_pseudometric z).nonneg i j]
    · rw [if_neg h,mul_zero]
      simp only [radialGap] at *
      unfold κ₀ at h
      linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => pair i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hs
  have he : (∑ i, ∑ j, mean (L i j)) = (1/2)*mean (B z) := by
    have h (g : Sample) : ∑ i, ∑ j, L i j g = (1/2)*B z g := by
      change ∑ i, ∑ j, depth _ _ (i,true) (j,false) = _
      rw [opposite_sum]; ring
    rw [← mean_mul,← funext h,mean_sum _ _ (fun i _ => integrable_finsetSum _ fun j _ => intL i j)]
    simp_rw [mean_sum _ _ (fun j _ => intL _ j)]
  rw [he] at hs
  change total (radialGap z) + _ + 3*total (planarW z) ≤ 3*((1/2)*mean (B z)) + κ₀*nearCount z κ₀ at hs
  obtain ⟨hocc,hnear⟩ := opposite_mass_root_occupancy hn hz hd
  have hκ := zero_lt_one.trans_le κ₀_ge_one
  have havg := mean_mono (integrable_const (nearCount z κ₀)) ((integrable_S hz).const_mul (annulusConstant κ₀))
    (fun g _ => hnear κ₀ hκ g)
  rw [mean_const,mean_mul] at havg
  let m := max (3/2) (κ₀ * annulusConstant κ₀)
  have hm₁ : 3/2 ≤ m := le_max_left ..
  have hm₂ : κ₀ * annulusConstant κ₀ ≤ m := le_max_right ..
  have hm₀ : 0 ≤ m := (by norm_num : (0:ℝ) ≤ 3/2).trans hm₁
  have hC : 128*m ≤ certificateConstant := le_max_right ..
  have hEZ : 0 ≤ total (correction z) + zValue (planarW z) :=
    add_nonneg ((Nat.cast_nonneg n).trans (correction_positive z).2.2) (zValue_nonneg _)
  calc
    _ ≤ (3/2)*mean (B z) + (κ₀*annulusConstant κ₀)*mean (S z) := by
      linarith [mul_le_mul_of_nonneg_left havg hκ.le]
    _ ≤ m*(mean (B z)+mean (S z)) := by
      rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hm₁ (mean_nonneg (B_nonneg z)))
        (mul_le_mul_of_nonneg_right hm₂ (mean_nonneg (S_nonneg z)))
    _ ≤ _ := by
      calc
        _ ≤ m*(128*(total (correction z)+zValue (planarW z))) := mul_le_mul_of_nonneg_left hocc hm₀
        _ = (128*m)*(total (correction z)+zValue (planarW z)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC hEZ

/-- Theorem 4.2, with the numerical constant fixed before the configuration is chosen. -/
theorem certificate_at_infinity : InfinitePlaceCertificates certificateConstant := by
  intro n z hn hz hd
  obtain ⟨_,hQ,_,ho,hpos⟩ := kernel_identities z hz hd
  have hdom (i j : Fin n) : max (-planarW z i j) 0 ≤ radialGap z i j := by
    by_cases h : i = j
    · subst j; simp [W_diag,radialGap]
    · exact (planar_split hz hd h).2.2
  refine ⟨correction z,ho,hQ,zero_le_one,hpos,trace_estimate hn hz hd,?_⟩
  apply (spreading hn _ _ (W_symm z) (W_diag z) (radial_pseudometric z) hdom).2
  simpa using joint_radial hn hz hd

end
end AngularRank.Whitney
