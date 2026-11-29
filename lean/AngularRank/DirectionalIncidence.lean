import AngularRank.Rays
import AngularRank.Places

/-! # Lemma 2.1 of the reduction -/

namespace AngularRank.Reduction

noncomputable section

open scoped Pointwise

private def level (b : Point) (τ : ℝ) : Set Point := {q | dot b q = τ}

/-- Distinct rays in the sector give distinct incident lines through any fixed point. -/
private theorem level_injective {P : Finset Point} {d : ℕ} (R : Rays P d) (p : Point) :
    Function.Injective (fun i => level (R.pin i) (dot (R.pin i) p)) := by
  intro i j he
  by_contra hij
  let q : Point := (p.1 - (R.pin i).2, p.2 + (R.pin i).1)
  have hq : q ∈ level (R.pin i) (dot (R.pin i) p) := by
    change _ * (_ - _) + _ * (_ + _) = _ * _ + _ * _
    ring
  dsimp only at he
  rw [he] at hq
  change (R.pin j).1 * (p.1 - (R.pin i).2) + (R.pin j).2 * (p.2 + (R.pin i).1) =
    (R.pin j).1 * p.1 + (R.pin j).2 * p.2 at hq
  have hz : R.s i * R.s j * detL (fun k => Real.cos (R.θ k)) (fun k => Real.sin (R.θ k)) i j = 0 := by
    dsimp [Rays.pin, unitAt, detL] at *
    linarith only [hq]
  exact (mul_ne_zero (mul_ne_zero (R.pos i).ne' (R.pos j).ne') (R.band.det_ne_zero hij)) hz

private theorem st_for_rays {C : ℝ} (hST : SzemerediTrotter C)
    {P : Finset Point} {d : ℕ} (R : Rays P d) :
    (P.card : ℝ) * d ≤ max 1 C * ((P.card : ℝ) ^ (2 / 3 : ℝ) *
      ((d : ℝ) * (dotSet P).card) ^ (2 / 3 : ℝ) + P.card + d * (dotSet P).card) := by
  classical
  let T := dotSet P
  let L := (Finset.univ ×ˢ T).image (fun it : Fin d × ℝ => level (R.pin it.1) it.2)
  have hline : ∀ l ∈ L, IsLine l := by
    rintro l hl
    obtain ⟨⟨i, τ⟩, _, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨(R.pin i).1, (R.pin i).2, τ, ?_, rfl⟩
    by_contra! h
    have hz : R.g i i = 0 := by simp [Rays.g, dot, h.1, h.2]
    exact (R.g_pos i i).ne' hz
  have hinc := Finset.card_le_card_of_injOn
    (s := P ×ˢ (Finset.univ : Finset (Fin d)))
    (t := (P ×ˢ L).filter (fun pl => pl.1 ∈ pl.2))
    (fun pi => (pi.1, level (R.pin pi.2) (dot (R.pin pi.2) pi.1))) (by
      rintro ⟨p, i⟩ hp
      have hp' := (Finset.mem_product.mp hp).1
      have hτ : dot (R.pin i) p ∈ T := mem_dotSet.mpr ⟨_, R.pin_mem i, _, hp', rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp',
        Finset.mem_image.mpr ⟨⟨i, _⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, hτ⟩, rfl⟩⟩, rfl⟩) (by
      rintro ⟨p, i⟩ _ ⟨q, j⟩ _ h
      have he : p = q := congrArg Prod.fst h
      subst q
      exact Prod.ext rfl (level_injective R p (congrArg Prod.snd h)))
  have hI : (P.card : ℝ) * d ≤ (((P ×ˢ L).filter (fun pl => pl.1 ∈ pl.2)).card : ℝ) := by
    exact_mod_cast (by simpa using hinc : P.card * d ≤ _)
  have hL : (L.card : ℝ) ≤ (d : ℝ) * (dotSet P).card := by
    exact_mod_cast (show L.card ≤ d * T.card by simpa using (Finset.card_image_le :
      L.card ≤ (Finset.univ ×ˢ T : Finset (Fin d × ℝ)).card))
  refine (hI.trans (hST P L hline)).trans ?_
  apply mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity) |>.trans
  apply mul_le_mul_of_nonneg_left _ ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left ..))
  gcongr

/-- Lemma 2.1 (directional incidence bound). The number of directions and the
number of points satisfy √(ND) ≤ (3 max(1,C))² t. -/
theorem directional_incidence_bound {C : ℝ} (hST : SzemerediTrotter C)
    {P : Finset Point} {d : ℕ} (R : Rays P d) (hd : 0 < d) :
    Real.sqrt ((P.card : ℝ) * d) ≤ (3 * max 1 C) ^ 2 * (dotSet P).card := by
  let N : ℝ := P.card
  let D : ℝ := d
  let t : ℝ := (dotSet P).card
  let B := max 1 C
  let m := 3 * B
  have hB : 1 ≤ B := le_max_left .. 
  have hm : 1 ≤ m := by dsimp [m]; linarith
  have hD : 0 < D := by dsimp [D]; exact_mod_cast hd
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hdN : D ≤ N := by
    dsimp [D, N]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin d) _ =>
      show 1 ≤ (R.A i).card from Finset.card_pos.mpr ⟨1, R.one i⟩)
    exact_mod_cast (show d ≤ P.card by rw [R.total]; simpa using h)
  have hN : 0 < N := hD.trans_le hdN
  have hNt : N ≤ D * t := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => R.occupancy_le i)
    dsimp [N, D, t]
    exact_mod_cast (show P.card ≤ d * (dotSet P).card by rw [R.total]; simpa using h)
  have hST' : N * D ≤ B * (N ^ (2 / 3 : ℝ) * (D * t) ^ (2 / 3 : ℝ) + N + D * t) :=
    st_for_rays hST R
  change Real.sqrt (N * D) ≤ m ^ 2 * t
  have small (h : N ≤ m * t) : Real.sqrt (N * D) ≤ m ^ 2 * t := by
    have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdN hN.le)
    rw [Real.sqrt_mul_self hN.le] at hs
    exact hs.trans (h.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (m-1)]) ht))
  by_cases ha : N * D ≤ m * N
  · apply small
    have h := (le_of_mul_le_mul_left (a := N) (b := D) (c := m) (by linarith only [ha]) hN)
    exact hNt.trans (mul_le_mul_of_nonneg_right h ht)
  by_cases hb : N * D ≤ m * (D * t)
  · apply small
    exact (mul_le_mul_iff_left₀ hD).mp (by linarith only [hb])
  have hmain : N * D ≤ m * (N ^ (2 / 3 : ℝ) * (D * t) ^ (2 / 3 : ℝ)) := by
    dsimp [m] at *
    linarith only [hST', ha, hb]
  have cube (x : ℝ) (hx : 0 ≤ x) : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  have h3 := pow_le_pow_left₀ (mul_nonneg hN.le hD.le) hmain 3
  rw [mul_pow m, mul_pow (N ^ (2 / 3 : ℝ)), cube N hN.le, cube _ (mul_nonneg hD.le ht)] at h3
  have hcancel : (N * D) * (N^2 * D^2) ≤ (m^3 * t^2) * (N^2 * D^2) := by
    linarith only [h3]
  have hsq := le_of_mul_le_mul_right hcancel (by positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hsq.trans ?_⟩
  calc m^3 * t^2 ≤ m * (m^3 * t^2) := le_mul_of_one_le_left (by positivity) hm
       _ = (m^2 * t)^2 := by ring

end
end AngularRank.Reduction
