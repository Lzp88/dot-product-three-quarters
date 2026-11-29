import AngularRank.TwoBudgets

/-! # The trace and matching bounds with zero defect

These are the first three steps of the rank-height argument. The joint
certificate inequality is not needed.
-/

namespace AngularRank.Budgets

/-- Summing the gap over the ordered off-diagonal entries gives a trace lower bound. -/
theorem gap_trace {n : ℕ} (hn : 1 ≤ n) {A : Mat n} (hA : A.PosSemidef) {g : ℝ}
    (hgap : ∀ i j, i ≠ j → A i j ≤ -g) :
    (n : ℝ) * ((n : ℝ) - 1) * g ≤ A.trace := by
  have row (i : Fin n) : ∑ j, A i j ≤ A i i + ((n : ℝ) - 1) * (-g) := by
    rw [← Finset.add_sum_erase _ (A i) (Finset.mem_univ i)]
    apply add_le_add_right
    simpa [Finset.card_erase_of_mem, Nat.cast_sub hn] using
      (Finset.sum_le_sum (s := Finset.univ.erase i) fun j hj => hgap i j (Finset.ne_of_mem_erase hj).symm)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => row i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have ht := total_nonneg hA
  change 0 ≤ ∑ i, ∑ j, A i j at ht
  change _ ≤ ∑ i, A i i
  linarith only [hs,ht]

/-- Steps 1–3 with the factor n in the matching budget cancelled. The right
side involves only the negative matchings, to be bounded by local heights. -/
theorem zero_defect_budget {n m : ℕ} (hn : 2 ≤ n) {μ : Fin m → ℝ} {W Q : Fin m → Mat n}
    {ρ g C₂ : ℝ} (hμ : ∀ l, 0 < μ l) (hg : 0 < g)
    (hc : ∀ l, Certificate (W l) (Q l) 0 (1/2) (5/2) C₂)
    (hgap : ∀ i j, i ≠ j → weightedSum μ Q i j ≤ -g)
    (hF : ∀ i j, i ≠ j → 0 ≤ -(weightedSum μ W i j))
    (hr : ((placeTable W).rank : ℝ) ≤ ρ)
    (hA : HasAuerbachBasis μ (Submodule.span ℝ (Set.range (placeTable W).row))) :
    (n : ℝ) * ((n : ℝ) - 1) * g ≤
      10 * ρ * ∑ l, μ l * matchingMax (fun i j => max (-(W l i j)) 0) := by
  have lo := gap_trace (by omega : 1 ≤ n)
    (weightedSum_posSemidef (fun l => (hμ l).le) (fun l => (hc l).psd)) hgap
  have ht := summed_trace (δ := fun _ => 0) hμ hc
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at ht
  have hE := total_le_trace hg hgap
  have hm := matching_budget hμ hF hr hA
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [show ∀ z : ℝ, 2 * ρ * ((n : ℝ) * z) = n * (2 * ρ * z) by intro z; ring] at hm
  have hm' := (mul_le_mul_iff_right₀ hn').mp hm
  linarith only [lo,ht,hE,hm']

end AngularRank.Budgets
