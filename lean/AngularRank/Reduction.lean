import AngularRank.DirectionalIncidence
import AngularRank.PrefixSum

/-!
# The reduction of Theorem 1.1 to the angular rank theorem

Sections 2 and 7 of the paper: the directional incidence bound (Lemma 2.1),
the weak form of Freiman's lemma (Lemma 2.2), the coset count (Lemma 2.3),
the prefix sum (Lemma 2.4), and the proof of Theorem 1.1.
-/

namespace AngularRank

noncomputable section

/-- **The reduction (Sections 2 and 7).** Assume the Szemerédi–Trotter
theorem and Freiman's lemma. Let `S` be a property of nonzero planar vectors
that is invariant under positive scaling, and suppose that the angular rank
bound `n ≤ K ρ²` holds for all unit vectors in the band that satisfy `S`.
Then every finite set `P` of at least two points whose nonzero points satisfy
`S` has at least `c |P|^{3/4}` dot products, with `c > 0` depending only on
the constants `C` and `K`.

With `S` true for all vectors this is the passage from Theorem 1.2 to
Theorem 1.1. -/
theorem distinct_dot_products_of_rank_bound {C K : ℝ}
    (hST : SzemerediTrotter C) (hFreiman : FreimanLemma)
    (S : ℝ × ℝ → Prop)
    (hScale : ∀ (p : ℝ × ℝ) (t : ℝ), 0 < t → S p → S (t • p))
    (hRank : ∀ (n : ℕ) (x y : Fin n → ℝ), 2 ≤ n →
      BandConfiguration (RingHom.id ℝ) x y → (∀ i, S (x i, y i)) →
      (n : ℝ) ≤ K * (mulRank (cosineSet (RingHom.id ℝ) x y) : ℝ) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (ℝ × ℝ), 2 ≤ P.card →
      (∀ p ∈ P, p ≠ 0 → S p) →
      c * (P.card : ℝ) ^ (3 / 4 : ℝ) ≤ ((dotSet P).card : ℝ) := by
  classical
  let A := (3 * max 1 C) ^ 2
  let B := 4 * Real.sqrt (max 1 K)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let F := (24 : ℝ) ^ (3 / 4 : ℝ) * Real.sqrt (A * B)
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨1 / F, one_div_pos.mpr hF, ?_⟩
  intro P hP hS
  obtain ⟨Q, a, hQP, hz, hne, hsize, harc⟩ := Reduction.exists_sector P hP
  obtain ⟨d, hd, ⟨R⟩⟩ := Reduction.exists_rays hne hz harc
  have hu (i : Fin d) : S (Reduction.unitAt (R.θ i)) := by
    have hp := R.pin_mem i
    have h := hScale _ (R.s i)⁻¹ (inv_pos.mpr (R.pos i))
      (hS _ (hQP hp) (fun he => hz (he ▸ hp)))
    simpa only [Reduction.Rays.pin, smul_smul, inv_mul_cancel₀ (R.pos i).ne', one_smul] using h
  let N : ℝ := Q.card
  let t : ℝ := (dotSet Q).card
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Finset.card_pos.mpr hne
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hi : Real.sqrt N * Real.sqrt d ≤ A * t := by
    rw [← Real.sqrt_mul hN.le]
    exact Reduction.directional_incidence_bound hST R hd
  have hp : N ≤ B * t * Real.sqrt d := Reduction.prefix_sum hFreiman S hRank R hu
  have hcombine : Real.sqrt N * N ≤ (A * B) * t^2 := by
    linarith only [mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg N),
      mul_le_mul_of_nonneg_left hi (mul_nonneg hB.le ht)]
  have hexp : (N ^ (3 / 4 : ℝ)) ^ 2 = Real.sqrt N * N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, Real.sqrt_eq_rpow,
      ← Real.rpow_add_one hN.ne']
    norm_num
  have hpow : N ^ (3 / 4 : ℝ) ≤ Real.sqrt (A * B) * t := by
    rw [← hexp] at hcombine
    simpa only [Real.sqrt_sq (Real.rpow_nonneg hN.le _),
      Real.sqrt_mul (mul_nonneg hA.le hB.le), Real.sqrt_sq ht] using Real.sqrt_le_sqrt hcombine
  have hsize' : (P.card : ℝ) ≤ 24 * N := by dsimp [N]; exact_mod_cast hsize
  have hbig := Real.rpow_le_rpow (Nat.cast_nonneg P.card) hsize' (by norm_num : 0 ≤ (3/4 : ℝ))
  rw [Real.mul_rpow (by norm_num) hN.le] at hbig
  have hfinal : (P.card : ℝ) ^ (3/4 : ℝ) ≤ t * F := by
    dsimp only [F]
    linarith only [hbig, mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (24 : ℝ) ^ (3/4 : ℝ))]
  have hsub : t ≤ (dotSet P).card := by
    dsimp [t]
    exact_mod_cast Finset.card_le_card (Reduction.dotSet_mono hQP)
  rw [one_div, inv_mul_eq_div]
  exact ((div_le_iff₀ hF).mpr hfinal).trans hsub

end

end AngularRank
