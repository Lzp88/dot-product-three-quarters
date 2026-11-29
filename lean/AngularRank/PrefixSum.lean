import AngularRank.Rays
import AngularRank.RankCost

/-! # The prefix estimate of Section 2 -/

namespace AngularRank.Reduction

noncomputable section

/-- Section 2 identifies each normalized pin product with the cosine of the rays. -/
private theorem normalized_pin {P : Finset Point} {d : ℕ} (R : Rays P d) (i j : Fin d) :
    R.g i j / Real.sqrt (R.g i i * R.g j j) =
      cosL (fun k => Real.cos (R.θ k)) (fun k => Real.sin (R.θ k)) i j := by
  rw [R.g_self, R.g_self, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (R.pos i).le,
    Real.sqrt_sq (R.pos j).le, R.g_eq]
  field_simp [(R.pos i).ne', (R.pos j).ne']

private theorem prefix_occupancy {K : ℝ} (hFreiman : FreimanLemma) (S : Point → Prop)
    (hRank : ∀ (n : ℕ) (x y : Fin n → ℝ), 2 ≤ n →
      BandConfiguration (RingHom.id ℝ) x y → (∀ i, S (x i, y i)) →
      (n : ℝ) ≤ K * (mulRank (cosineSet (RingHom.id ℝ) x y) : ℝ) ^ 2)
    {P : Finset Point} {d : ℕ} (R : Rays P d) (hu : ∀ i, S (unitAt (R.θ i))) (k : Fin d) :
    Real.sqrt (k.val + 1 : ℕ) * (R.A k).card ≤
      2 * Real.sqrt (max 1 K) * (dotSet P).card := by
  classical
  let n := k.val + 1
  let h := (R.A k).card
  let t := (dotSet P).card
  let M := max 1 K
  have hM : 1 ≤ M := le_max_left .. 
  have hsM : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM
  change Real.sqrt n * h ≤ 2 * Real.sqrt M * t
  by_cases hn : 2 ≤ n
  · have hnd : n ≤ d := k.isLt
    let e := Fin.castLE hnd
    let x (i : Fin n) := Real.cos (R.θ (e i))
    let y (i : Fin n) := Real.sin (R.θ (e i))
    have hband : BandConfiguration (RingHom.id ℝ) x y :=
      ⟨fun i => R.band.unit (e i), fun i j hij => R.band.band _ _ ((Fin.castLE_injective hnd).ne hij)⟩
    let ρ := mulRank (cosineSet (RingHom.id ℝ) x y)
    have hR : (n : ℝ) ≤ K * (ρ : ℝ)^2 := hRank n x y hn hband (fun i => hu (e i))
    have hroot : Real.sqrt n ≤ Real.sqrt M * ρ := by
      have hle := hR.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K) (sq_nonneg _))
      simpa only [Real.sqrt_mul (by positivity : 0 ≤ max 1 K), Real.sqrt_sq (Nat.cast_nonneg _)]
        using Real.sqrt_le_sqrt hle
    have hsub (i : Fin n) : ∃ A ⊆ R.A (e i), A.card = h :=
      Finset.exists_subset_card_eq (R.ordered (show e i ≤ k from Nat.le_of_lt_succ i.isLt))
    choose B hB hc using hsub
    let g (i j : Fin n) := R.g (e i) (e j)
    let c (ij : Fin n × Fin n) := g ij.1 ij.2 / Real.sqrt (g ij.1 ij.1 * g ij.2 ij.2)
    have hcost : ((mulRank (Set.range c) : ℝ) + 2) * h ≤ 2 * t :=
      dot_products_pay_for_rank hFreiman (by omega : 0 < n) (Finset.card_pos.mpr ⟨1, R.one k⟩)
        g (fun i j => R.g_pos _ _) B (fun i a ha => R.apos _ _ (hB _ ha)) hc (dotSet P)
        (fun i j a ha b hb => R.products.mpr ⟨_, _, _, hB _ ha, _, hB _ hb, rfl⟩)
    have hcos : cosineSet (RingHom.id ℝ) x y ⊆ Set.range c := by
      rintro _ ⟨i,j,_,rfl⟩
      exact ⟨(i,j), normalized_pin R (e i) (e j)⟩
    let _ : Module.Finite ℚ (Submodule.span ℚ (Real.log '' Set.range c)) :=
      Module.Finite.span_of_finite ℚ ((Set.finite_range c).image _)
    have hr : (ρ : ℝ) ≤ mulRank (Set.range c) := by
      exact_mod_cast Submodule.finrank_mono (Submodule.span_mono (R := ℚ) (Set.image_mono hcos))
    have hpay : (ρ : ℝ) * h ≤ 2 * t := by
      linarith only [hcost, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg h : 0 ≤ (h : ℝ)),
        (Nat.cast_nonneg h : 0 ≤ (h : ℝ))]
    calc Real.sqrt n * h ≤ (Real.sqrt M * ρ) * h :=
           mul_le_mul_of_nonneg_right hroot (Nat.cast_nonneg _)
         _ = Real.sqrt M * (ρ * h) := by ring
         _ ≤ Real.sqrt M * (2 * t) := mul_le_mul_of_nonneg_left hpay (Real.sqrt_nonneg _)
         _ = _ := by ring
  · have he : n = 1 := by dsimp [n] at *; omega
    rw [he]
    simp only [Nat.cast_one, Real.sqrt_one, one_mul]
    have ht : (h : ℝ) ≤ t := by dsimp [h,t]; exact_mod_cast R.occupancy_le k
    exact ht.trans (le_mul_of_one_le_left (Nat.cast_nonneg t) (by linarith))

/-- Lemma 2.4 (prefix sum). Applying the angular rank bound to each initial
segment of the rays gives N ≤ 4 √(max 1 K) t √D. -/
theorem prefix_sum {K : ℝ} (hFreiman : FreimanLemma) (S : Point → Prop)
    (hRank : ∀ (n : ℕ) (x y : Fin n → ℝ), 2 ≤ n →
      BandConfiguration (RingHom.id ℝ) x y → (∀ i, S (x i, y i)) →
      (n : ℝ) ≤ K * (mulRank (cosineSet (RingHom.id ℝ) x y) : ℝ) ^ 2)
    {P : Finset Point} {d : ℕ} (R : Rays P d) (hu : ∀ i, S (unitAt (R.θ i))) :
    (P.card : ℝ) ≤ 4 * Real.sqrt (max 1 K) * (dotSet P).card * Real.sqrt d := by
  classical
  let f (j : ℕ) := Real.sqrt (j : ℝ)
  let L := 2 * Real.sqrt (max 1 K) * (dotSet P).card
  have hstep (i : Fin d) : ((R.A i).card : ℝ) ≤ 2 * L * (f (i.val+1) - f i.val) := by
    have ha : f i.val ≤ f (i.val+1) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ i.val)
    have hdiff : 0 ≤ f (i.val+1) - f i.val := sub_nonneg.mpr ha
    have hone : 1 ≤ 2 * (f (i.val+1) - f i.val) * f (i.val+1) := by
      have h₁ := Real.sq_sqrt (Nat.cast_nonneg (i.val+1) : (0 : ℝ) ≤ _)
      have h₀ := Real.sq_sqrt (Nat.cast_nonneg i.val : (0 : ℝ) ≤ _)
      change f (i.val+1)^2 = _ at h₁
      change f i.val^2 = _ at h₀
      push_cast at h₁
      nlinarith only [h₁, h₀, sq_nonneg (f (i.val+1) - f i.val)]
    have hp : f (i.val+1) * (R.A i).card ≤ L := prefix_occupancy hFreiman S hRank R hu i
    linarith only [mul_le_mul_of_nonneg_right hone (Nat.cast_nonneg (R.A i).card : 0 ≤ (_ : ℝ)),
      mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdiff)]
  have htel : ∑ i : Fin d, (f (i.val+1) - f i.val) = f d := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i), Finset.sum_range_sub]
    simp [f]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hstep i)
  rw [← Finset.mul_sum, htel] at hsum
  rw [R.total, Nat.cast_sum]
  dsimp only [L, f] at hsum
  linarith only [hsum]

end
end AngularRank.Reduction
