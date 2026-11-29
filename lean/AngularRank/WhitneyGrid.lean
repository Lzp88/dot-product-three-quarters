import AngularRank.WhitneyStatistics
import AngularRank.WhitneyIncidence
import AngularRank.WhitneyDepthMean

/-! # Lemma 6.4. Comparison of the realized Whitney forest with the mean correction -/

namespace AngularRank.Whitney
open Grid Real MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section
variable {n : ℕ}

/-- The squared-imbalance statistic of Lemma 6.4 as a weighted sum over realized levels. -/
theorem D_stat (z : Fin n → ℂ) (g : Sample) : D z g = w * nodeStat (signedPoint z) energy g := by
  rw [D,SignedForest.mass_Q]
  simp_rw [imbalance_eq]
  exact sum_nodes .. 

/-- The occupancy statistic of Lemma 6.4 as a sum of signed-point trace contributions. -/
theorem N_stat (z : Fin n → ℂ) (g : Sample) :
    N z g = w * ∑ p, nodeStat (signedPoint z) (single p) g := by
  rw [N,SignedForest.trace_Q,sum_nodes]
  unfold nodeStat
  congr 1
  rw [Finset.sum_comm (f := fun p k => ∑ A, if Occurs (signedPoint z) g k A then single p A else 0)]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : Occurs (signedPoint z) g k A
  · simpa only [if_pos h] using node_trace z h
  · simp [h]

/-- The squared-imbalance statistic averaged in Lemma 6.4 is integrable. -/
theorem integrable_D (z : Fin n → ℂ) : Integrable (D z) raw := by
  simp_rw [funext (D_stat z)]
  exact (integrable_stat _ _).const_mul _

/-- The occupancy statistic averaged in Lemma 6.4 is integrable. -/
theorem integrable_N (z : Fin n → ℂ) : Integrable (N z) raw := by
  rw [funext (N_stat z)]
  exact (integrable_finsetSum _ fun _ _ => integrable_stat _ _).const_mul _

/-- The trace loss in Lemma 6.4 is bounded by a single large-scale separation for each point and level. -/
private theorem lost_at {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) (g : Sample) (k : ℤ)
    (p : Fin n × Bool) :
    (∑ A, if Full (signedPoint z) g k A then ENNReal.ofReal (single p A) else 0) ≤
    (∑ A, if Occurs (signedPoint z) g k A then ENNReal.ofReal (single p A) else 0) +
    countAt false (Ioi (b*‖signedPoint z p‖)) (signedPoint z p) (-signedPoint z p) g k := by
  let X := signedPoint z
  by_cases ha : Admissible g k (X p)
  · refine le_trans ?_ (le_add_of_nonneg_right (zero_le))
    apply Finset.sum_le_sum
    intro A _
    by_cases hh : Full X g k A
    · rw [if_pos hh]
      by_cases hp : p ∈ A
      · rw [if_pos (show Occurs X g k A from ⟨hh.1,p,full_members hh hp,ha⟩)]
      · simp [single,hp]
    · rw [if_neg hh]; exact zero_le
  · refine le_trans ?_ (le_add_of_nonneg_left (zero_le))
    let U := members (lab g k ∘ X) p
    rw [Finset.sum_eq_single U,count_false]
    · by_cases hf : Full X g k U
      · rw [if_pos hf]
        by_cases hs : p ∈ U ∧ flip p ∉ U
        · have h₁ : b*‖X p‖ < s g k := lt_of_not_ge fun hh => ha (admissible_of_small (signed_nonzero hz _) hh)
          have h₂ : lab g k (X p) ≠ lab g k (-X p) := by
            intro hl
            apply hs.2
            apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
            change lab g k (signedPoint z (flip p)) = lab g k (X p)
            rw [point_flip]; exact hl.symm
          rw [if_pos (show s g k ∈ Ioi (b*‖X p‖) ∧ _ from ⟨h₁,h₂⟩)]
          simp [single,hs]
        · simp [single,hs]
      · rw [if_neg hf]; exact zero_le
    · intro A _ hA
      by_cases hf : Full X g k A
      · have hp : p ∉ A := fun hh => hA (full_members hf hh)
        simp [single,hp]
      · exact if_neg hf
    · simp

/-- The trace cost of discarding nonadmissible cells is bounded independently for each
signed point by integrating its separation from its antipode. -/
theorem lost_per_point {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) (hX : Function.Injective (signedPoint z))
    (p : Fin n × Bool) :
    (∑ A, mass (signedPoint z) A * single p A) ≤
      (∫ g, nodeStat (signedPoint z) (single p) g ∂raw) + traceLoss := by
  let X := signedPoint z
  let stat := nodeStat X (single p)
  have hi := integrable_stat X (single p)
  have hn := stat_nonneg X (single_nonneg p)
  have hc := traceLoss_nonneg
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg hn) hc)).mp
  rw [ENNReal.ofReal_add (integral_nonneg hn) hc,← full_stat_integral X hX (single_nonneg p) (single_univ p)]
  calc
    _ ≤ ∫⁻ g, ENNReal.ofReal (stat g) + ∑' k, countAt false (Ioi (b*‖X p‖)) (X p) (-X p) g k ∂raw := by
      apply lintegral_mono_ae
      filter_upwards [valid_ae] with g hg
      rw [show stat g = nodeStat X (single p) g from rfl,stat_enn X hX (single_nonneg p) hg,← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun k => lost_at hz g k p
    _ ≤ _ := by
      rw [lintegral_add_left' (hi.aemeasurable.ennreal_ofReal),
        ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)]
      exact add_le_add le_rfl (separated_count _ (signed_nonzero hz p))

/-- Lemma 6.4, forest and grid. Both bounds are expectations over the same law
that defines the deterministic correction matrix. -/
theorem forest_and_grid {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0)
    (hd : ∀ i j, i ≠ j → z i ≠ z j ∧ z i ≠ -z j) :
    mean (D z) ≤ 2*(total (correction z) - n) ∧
    2*(correction z).trace - (2 + 2*traceLoss)*n ≤ mean (N z) := by
  have hX := signedPoint_injective hz hd
  have cancel (f : Sample → ℝ) : mean (fun g => w*f g) = ∫ g, f g ∂raw := by
    rw [mean,integral_const_mul,mul_div_cancel_left₀ _ w_pos.ne']
  constructor
  · rw [funext (D_stat z),cancel,correction_total]
    exact expected_stat_le _ hX (fun A => sq_nonneg _) energy_univ
  · have hs := Finset.sum_le_sum (s := Finset.univ) fun p _ => lost_per_point hz hX p
    rw [← correction_trace,Finset.sum_add_distrib] at hs
    rw [funext (N_stat z),cancel,integral_finsetSum _ (fun p _ => integrable_stat _ _)]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hs
    linarith

end
end AngularRank.Whitney
